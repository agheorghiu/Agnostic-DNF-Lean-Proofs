import DNF.Updates
import Mathlib.Data.Nat.Log

/-! Compile a residual search and fresh validation samples into a fixed
array of line addresses. The evaluator has no further access to the oracle. -/
noncomputable section
open Finset Real
namespace DNF.Update
variable {X S P I : Type} [Fintype X] [Nonempty X] [Fintype P] [Fintype I] [Nonempty I]
  [Numbered I]
  {N T : ℕ} {γ ξ : ℝ}

structure Search (X S P I : Type) where
  draw : Law S
  site : S → P → X
  list : S → Score X → (P → ℝ) → I → Score X

namespace Search
variable (A : Search X S P I)

def Uniform : Prop := ∀ i g, A.draw.avg (fun s => g (A.site s i)) = (uniform X).avg g

def options (h : X → ℝ) (v : Score X) (s : S) :=
  A.list s v (residual h v ∘ A.site s)

def Success (h : X → ℝ) (goal : Score X → Prop) (γ ξ : ℝ) :=
  ∀ v, ¬goal v → A.draw.prob (fun s => ¬∃ i,
    γ ≤ |corr (residual h v) (A.options h v s i).val|) ≤ ξ

abbrev Stage (S X : Type) (N : ℕ) := S × (Fin N → X)
abbrev Pos (P : Type) (N : ℕ) := P ⊕ Fin N

def sample (N : ℕ) : Law (Stage S X N) :=
  A.draw.bind fun s => ((uniform X).iid N).map (Prod.mk s)

def point (t : Stage S X N) : Pos P N → X := Sum.elim (A.site t.1) t.2

def update (γ : ℝ) (t : Stage S X N) (a : Pos P N → ℝ) (v : Score X) :=
  let data := fun j => (a j - v.val (A.point t j))/2
  let cs := A.list t.1 v (data ∘ Sum.inl)
  step γ v cs (estimate cs t.2 (data ∘ Sum.inr))

omit [Fintype P] in
theorem update_bound [NeZero N] {h : X → ℝ} (hh : Bounded h) {goal : Score X → Prop}
    (ha : A.Success h goal γ ξ) (hg : 0 ≤ γ) (hx : 0 ≤ ξ) (v : Score X) :
    (A.sample N).prob (fun t =>
      ¬Good goal h γ v (A.update γ t (h ∘ A.point t) v)) ≤
      ξ + 2*Fintype.card I*exp (-2*N*(γ/8)^2) := by
  let find := fun s => ¬goal v → ∃ i, γ ≤ |corr (residual h v) (A.options h v s i).val|
  have hf : A.draw.prob (fun s => ¬find s) ≤ ξ := by
    by_cases k : goal v
    · simpa [find,k,Law.prob,Law.const] using hx
    · simpa [find,k] using ha v k
  rw [sample, prob_event, Law.avg_bind, add_comm ξ, ← one_mul ξ]
  apply A.draw.on_success (by positivity) zero_le_one _ _ hf
  · intro s hs
    rw [Law.avg_map]
    refine le_trans ?_ (score_accurate (bounded hh v) (A.options h v s) N hg)
    apply Law.prob_mono
    intro z bad
    by_contra! k
    exact bad (step_good hh v goal _ _ hg hs k)
  · exact fun _ => Law.le _ fun _ => event_le _

def exec (γ : ℝ) : ∀ {t : ℕ}, (Fin t → Stage S X N) →
    (Fin t × Pos P N → ℝ) → Score X → Score X
  | 0, _, _, v => v
  | t+1, tape, data, v =>
    match A.update γ (tape 0) (fun j => data (0,j)) v with
    | none => v
    | some u => exec γ (fun i : Fin t => tape i.succ) (fun j => data (j.1.succ,j.2)) u

def sites (tape : Fin T → Stage S X N) (j : Fin T × Pos P N) := A.point (tape j.1) j.2

def perform (h : X → ℝ) (γ : ℝ) (v : Score X) (tape : Fin T → Stage S X N) :=
  A.exec γ tape (h ∘ A.sites tape) v

omit [Fintype P] in
theorem perform_bound [NeZero N] {h : X → ℝ} (hh : Bounded h) {goal : Score X → Prop}
    (ha : A.Success h goal γ ξ) (hg : 0 ≤ γ) (hx : 0 ≤ ξ)
    (T : ℕ) (v : Score X) (limit : dist h v < T*γ^2) :
    ((A.sample N).iid T).prob (fun tape => ¬goal (A.perform h γ v tape)) ≤
      T*(ξ + 2*Fintype.card I*exp (-2*N*(γ/8)^2)) := by
  induction T generalizing v with
  | zero =>
    have h0 : 0 ≤ dist h v := Law.ge _ fun _ => sq_nonneg _
    simp only [Nat.cast_zero, zero_mul] at limit; linarith
  | succ T ih =>
    let next := fun t : Stage S X N => A.update γ t (h ∘ A.point t) v
    rw [Nat.cast_succ] at limit
    rw [Law.iid,prob_event,Law.avg_bind,Nat.cast_succ,add_mul,← one_mul
      (1*(ξ + 2*Fintype.card I*exp (-2*N*(γ/8)^2))),one_mul (ξ + _)]
    apply (A.sample N).on_success (p := fun t => Good goal h γ v (next t))
      (by positivity) zero_le_one _ _ (A.update_bound hh ha hg hx v)
    · intro t ht
      rw [Law.avg_map]
      have e (r : Fin T → Stage S X N) :
          A.perform h γ v (Fin.cons (α := fun _ => Stage S X N) t r) =
            match next t with
            | none => v
            | some u => A.perform h γ u r := by
        simp only [perform,exec,sites,Function.comp_def,
          Fin.cons_zero, Fin.cons_succ, next]
      cases hnext : next t with
      | none =>
        rw [hnext] at ht
        apply Law.le
        intro r
        rw [e,hnext]
        exact (event_false (not_not.mpr ht)).le.trans (by positivity)
      | some u =>
        rw [hnext] at ht
        change dist h u ≤ _ at ht
        refine le_trans ?_ (ih u (by linarith))
        rw [prob_event]
        exact Law.mono _ fun r => by rw [e,hnext]
    · exact fun _ => Law.le _ fun _ => event_le _

def width (P : Type) [Fintype P] (N T : ℕ) := Fintype.card (Fin T × Pos P N)

theorem width_eq : width P N T = T*(Fintype.card P + N) := by
  simp [width,Pos]

variable [Numbered P]
def compile (γ : ℝ) (tape : Fin T → Stage S X N) : Line X (width P N T) :=
  let e := Numbered.fin (Fin T × Pos P N)
  ⟨A.sites tape ∘ e.symm,fun data => (A.exec γ tape (data ∘ e) Quadratic.zero).val,
   fun data _ => (A.exec γ tape (data ∘ e) Quadratic.zero).property⟩

def program (γ : ℝ) (N T : ℕ) : Law (Line X (width P N T)) :=
  ((A.sample N).iid T).map (A.compile γ)

omit [Fintype P] [Fintype I] [Nonempty I] [Numbered I] [Numbered P] in
theorem point_uniform (hu : A.Uniform) (i : Pos P N) (f : X → ℝ) :
    (A.sample N).avg (fun t => f (A.point t i)) = (uniform X).avg f := by
  cases i with
  | inl i => simp [sample,point,Law.const,hu i f]
  | inr i => simp [sample,point,Law.iid_coord,Law.const]

theorem marginal (hu : A.Uniform) (j : Fin (width P N T)) (f : X → ℝ) :
    (A.program γ N T).avg (fun l => f (l.site j)) = (uniform X).avg f := by
  let p := (Numbered.fin (Fin T × Pos P N)).symm j
  exact ((A.sample N).iid_coord p.1 (fun t => f (A.point t p.2))).trans (A.point_uniform hu _ _)

theorem guarantee [NeZero N] {h : X → ℝ} (hh : Bounded h) (G : (X → ℝ) → Prop)
    (ha : A.Success h (fun v => G v.val) γ ξ) (hg : 0 ≤ γ) (hx : 0 ≤ ξ)
    (limit : 1 < T*γ^2) :
    (A.program γ N T).prob (fun l => ¬G (l.run h)) ≤
      T*(ξ + 2*Fintype.card I*exp (-2*N*(γ/8)^2)) := by
  have h0 : dist h Quadratic.zero ≤ 1 := by
    apply Law.le
    intro x
    simpa [Quadratic.zero] using pow_le_one₀ (abs_nonneg _) (hh x) (n := 2)
  refine le_trans ?_ (A.perform_bound (N := N) hh ha hg hx T Quadratic.zero
    (h0.trans_lt limit))
  simp only [program,prob_event,Law.avg_map,Line.run,compile,Function.comp_def,
    Equiv.symm_apply_apply,perform]
  exact le_rfl

end Search

def rounds (γ : ℝ) := ⌈2/γ^2⌉₊ + 1
def allowance (γ η : ℝ) := η/(2*rounds γ)

/-- Bound a natural logarithm by a bit count. This keeps transcendental
functions out of the sample sizes, even when ceilings matter. -/
def logCount (x : ℝ) : ℝ := Nat.clog 2 ⌈x⌉₊

theorem le_logCount {x : ℝ} (hx : 0 < x) : log x ≤ logCount x := by
  have h : x ≤ (2:ℝ)^(Nat.clog 2 ⌈x⌉₊) :=
    (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈x⌉₊)
  refine (log_le_log hx h).trans ?_
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

def checks (γ ξ : ℝ) (M : ℕ) := ⌈logCount (2*M/ξ)/(2*(γ/8)^2)⌉₊ + 1

instance (γ ξ : ℝ) (M : ℕ) : NeZero (checks γ ξ M) := by unfold checks; infer_instance

theorem enough (hg : 0 < γ) : 1 < rounds γ * γ^2 := by
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < γ^2)).mp (Nat.le_ceil (2/γ^2))
  rw [rounds,Nat.cast_succ]
  nlinarith

theorem allow_pos (γ : ℝ) {η : ℝ} (h : 0 < η) : 0 < allowance γ η := by
  unfold allowance rounds; positivity

theorem enough_checks {a : ℝ} (ha : 0 < a) (hx : 0 < ξ) {n : ℕ}
    (h : logCount (a/ξ)/(2*(γ/8)^2) ≤ n) (hg : 0 < γ) :
    a*exp (-2*n*(γ/8)^2) ≤ ξ := by
  rw [show -2*n*(γ/8)^2 = -((n:ℝ)*(2*(γ/8)^2)) by ring,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),mul_comm ξ,← div_le_iff₀ hx]
  exact (log_le_iff_le_exp (by positivity)).mp
    ((le_logCount (by positivity)).trans ((div_le_iff₀ (by positivity)).mp h))

namespace Search
variable (A : Search X S P I) {η : ℝ}
  [Numbered P]

def length (P I : Type) [Fintype P] [Fintype I] (γ η : ℝ) :=
  width P (checks γ (allowance γ η) (Fintype.card I)) (rounds γ)

def solve (γ η : ℝ) : Law (Line X (length P I γ η)) :=
  A.program γ _ _

theorem solves {h : X → ℝ} (hh : Bounded h) (G : (X → ℝ) → Prop)
    (ha : A.Success h (fun v => G v.val) γ (allowance γ η))
    (hg : 0 < γ) (he : 0 < η) :
    (A.solve γ η).prob (fun l => ¬G (l.run h)) ≤ η := by
  let ξ := allowance γ η
  have hx : 0 < ξ := allow_pos γ he
  have check := enough_checks (by positivity : 0 < 2*(Fintype.card I:ℝ)) hx
    (n := checks γ ξ (Fintype.card I)) ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (Nat.le_succ _))) hg
  refine (A.guarantee (N := checks γ ξ (Fintype.card I)) hh G ha hg.le hx.le
    (enough hg)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl check) (Nat.cast_nonneg _)).trans_eq ?_
  change (rounds γ:ℝ)*(allowance γ η + allowance γ η) = η
  rw [← two_mul,← mul_assoc,mul_comm _ 2,allowance,mul_div_cancel₀ _ (by unfold rounds; positivity)]

end Search
end DNF.Update
