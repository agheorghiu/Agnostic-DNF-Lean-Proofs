import DNF.Learning
import Mathlib.Data.Fintype.Powerset

/-! Elementary learning bounds in the introduction: finite class samples,
negative-example elimination, and the weak advantage for a balanced OR. -/
noncomputable section
open Finset Real
namespace DNF.Intro
open Circuit Restriction Description
variable {n s w N m : ℕ} {ε δ : ℝ}

abbrev Code (n s : ℕ) := Bool × (Fin s → Option (Mask n))

def formula (a : Code n s) : Pred n := fun x =>
  (∀ i r, a.2 i = some r → ¬agrees r x) ↔ a.1 = true

theorem codes (n s : ℕ) : Fintype.card (Code n s) = 2*(3^n+1)^s := by
  simp [Code,Mask,Fintype.card_fun]

theorem represents {f : Pred n} (h : Agnostic.Size s f) : ∃ a : Code n s, formula a = f := by
  classical
  obtain ⟨b,C,hs,hf⟩ := h
  let m (T : Pattern n) : Mask n := fun i => if i ∈ T.vars then some (T.val i) else none
  have e (T : Pattern n) (x) : agrees (m T) x ↔ T.holds x := by
    refine ⟨fun k i hi => k i _ (by simp [m,hi]),fun k i a ha => ?_⟩
    by_cases hi : i ∈ T.vars <;> simp [m,hi] at ha
    exact (k i hi).trans ha
  obtain ⟨u,hu⟩ := Local.slots (C.toFinset_card_le.trans hs)
  refine ⟨(b,fun i => (u i).map m),?_⟩
  funext x
  rw [formula,hf]
  apply propext
  refine iff_congr ?_ Iff.rfl
  constructor
  · intro h T ht
    obtain ⟨i,hi⟩ := (hu T).mp (List.mem_toFinset.mpr ht)
    exact fun hx => h i (m T) (by simp [hi]) ((e T x).mpr hx)
  · intro h i r hr
    obtain ⟨T,hT,rfl⟩ := Option.map_eq_some_iff.mp hr
    exact fun hx => h T (List.mem_toFinset.mp ((hu T).mpr ⟨i,hT⟩)) ((e T x).mp hx)

theorem uniform_sample (s N : ℕ) [NeZero N] (y : Score (Word n)) (he : 0 ≤ ε) :
    ((examples y).iid N).prob (fun z => ∃ f, Agnostic.Size s f ∧
      ε < |Law.sampleAvg (loss (Agnostic.sign f)) z - risk y.val (signed f)|) ≤
      2*(2*((3:ℝ)^n+1)^s)*exp (-2*N*ε^2) := by
  let H (a : Code n s) := Agnostic.sign (formula a)
  have h := (examples y).validation (fun i => loss (H i))
    (fun i x => by rcases binary_loss (H i) x with h|h <;> simp [h]) N he
  rw [codes] at h
  push_cast at h
  refine le_trans ?_ h
  apply Law.prob_mono
  rintro z ⟨f,hf,hz⟩
  obtain ⟨a,rfl⟩ := represents hf
  exact ⟨a,by rw [risk_identity]; exact hz⟩

abbrev Terms (n w : ℕ) :=
  Σ i : Fin w, {S : Finset (Fin n) // S.card = i.val+1} × Word (i.val+1)

theorem terms (n w : ℕ) : Fintype.card (Terms n w) =
    ∑ i : Fin w, n.choose (i.val+1)*2^(i.val+1) := by
  simp [Terms,Fintype.card_sigma,Word,Fintype.card_fun]

def condition (u : Terms n w) : Pred n := fun x => ∀ j,
  x (u.2.1.val.orderEmbOfFin u.2.1.property j) = u.2.2 j

theorem enumerate (T : Pattern n) (lo : 0 < T.vars.card) (hi : T.vars.card ≤ w) :
    ∃ u : Terms n w, condition u = T.holds := by
  let i : Fin w := ⟨T.vars.card-1,by omega⟩
  have p : T.vars.card = i.val+1 := by unfold i; simp; omega
  refine ⟨⟨i,⟨T.vars,p⟩,T.val ∘ T.vars.orderEmbOfFin p⟩,?_⟩
  funext x
  refine propext ⟨fun h a ha => ?_,fun h j => h _ (T.vars.orderEmbOfFin_mem p j)⟩
  obtain ⟨j,hj⟩ := (T.vars.orderIsoOfFin p).surjective ⟨a,ha⟩
  have e : T.vars.orderEmbOfFin p j = a := congrArg Subtype.val hj
  rw [← e]
  exact h j

section
variable {I : Type} (R : I → Pred n) (Y : Pred n)

def keep (z : Fin N → Word n) (i : I) := ∀ j, ¬(R i (z j) ∧ ¬Y (z j))
def predict (z : Fin N → Word n) : Pred n := fun x => ∃ i, keep R Y z i ∧ R i x

theorem elimination [Fintype I] (μ : Law (Word n)) (N : ℕ) {τ : ℝ} (ht : 0 ≤ τ)
    (real : ∀ x, Y x → ∃ i, R i x ∧ ∀ y, R i y → Y y) :
    (∀ z : Fin N → Word n, ∀ x, Y x → predict R Y z x) ∧
    (μ.iid N).prob (fun z => Fintype.card I*τ <
      μ.prob (fun x => ¬(Y x ↔ predict R Y z x))) ≤ Fintype.card I*exp (-(N:ℝ)*τ) := by
  classical
  have pos (z : Fin N → Word n) (x) (hx : Y x) : predict R Y z x := by
    obtain ⟨i,h,e⟩ := real x hx
    exact ⟨i,fun j u => u.2 (e _ u.1),h⟩
  let err (i : I) := fun x => R i x ∧ ¬Y x
  let bad (i : I) (z : Fin N → Word n) := τ < μ.prob (err i) ∧ keep R Y z i
  have each (i) : (μ.iid N).prob (bad i) ≤ exp (-(N:ℝ)*τ) := by
    by_cases h : τ < μ.prob (err i)
    · refine le_trans ((μ.iid N).prob_mono (q := fun z => ∀ j, ¬err i (z j))
        (fun _ h => h.2)) ?_
      rw [μ.all_iid (fun x => ¬err i x) N,neg_mul,← mul_neg,exp_nat_mul]
      apply pow_le_pow_left₀ (μ.prob_nonneg _)
      rw [μ.prob_not]
      exact (sub_le_sub_left h.le _).trans (one_sub_le_exp_neg _)
    · have e : bad i = fun _ => False := by funext; simp [bad,h]
      rw [e]
      simp [Law.prob,Law.const,(exp_pos _).le]
  refine ⟨pos,le_trans ?_ (((μ.iid N).union_bound bad).trans ?_)⟩
  · apply Law.prob_mono
    intro z hz
    by_contra no
    have h : ∀ i, ¬bad i z := not_exists.mp no
    have cost (i : I) : μ.prob (fun x => keep R Y z i ∧ err i x) ≤ τ := by
      by_cases k : keep R Y z i
      · simpa [k] using (le_of_not_gt (fun g => h i ⟨g,k⟩) : μ.prob (err i) ≤ τ)
      · simp [k,Law.prob,Law.const,ht]
    apply not_le.mpr hz
    refine le_trans ?_ ((μ.union_bound fun i x => keep R Y z i ∧ err i x).trans ?_)
    · apply μ.prob_mono
      intro x hx
      have a : ¬Y x := fun hy => hx ⟨pos z x,fun _ => hy⟩
      have u : predict R Y z x := by by_contra no; exact hx (iff_of_false a no)
      obtain ⟨i,b,c⟩ := u
      exact ⟨i,b,c,a⟩
    · simpa using sum_le_card_nsmul univ _ τ (fun i _ => cost i)
  · simpa using sum_le_card_nsmul univ _ _ (fun i _ => each i)

end

def disjoin (C : Fin m → Pred n) : Pred n := fun x => ∃ i, C i x

theorem weak_or [NeZero m] (C : Fin m → Pred n)
    (bal : (uniform _).prob (disjoin C) = 1/2) :
    ∃ i, risk (signed (disjoin C)) (signed (C i)) ≤ 1/2-1/(2*(m:ℝ)) := by
  let μ := uniform (Word n)
  have p : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have big : ∃ i, 1/(2*(m:ℝ)) ≤ μ.prob (C i) := by
    by_contra! h
    have e := (μ.union_bound C).trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      show (m:ℝ)*(1/(2*m)) = 1/2 by field_simp; ring] at e
    exact (not_lt_of_ge bal.ge) e
  obtain ⟨i,hi⟩ := big
  have e (x) : signed (disjoin C) x*signed (C i) x =
      1-2*event (disjoin C x)+2*event (C i x) := by
    by_cases h : C i x
    · have a : disjoin C x := ⟨i,h⟩
      norm_num [signed,bit,a,h]
    · simp [signed,bit,h]
  refine ⟨i,?_⟩
  simp only [risk,corr,e,Law.add,Law.sub,Law.const,Law.scale,← prob_event,bal]
  unfold μ at hi
  linarith

theorem weak_learner [NeZero m] (C : Fin m → Pred n)
    (hs : ∀ i, Agnostic.Size s (C i)) (bal : (uniform _).prob (disjoin C) = 1/2)
    (hd : 0 < δ) :
    let e := 1/(4*(m:ℝ))
    let y := Threshold.label (Agnostic.sign (disjoin C))
    (Agnostic.algorithm 0 (Agnostic.U s e+2) y e δ).prob
      (fun h => 1/2-e < risk y.val h.val) ≤ δ := by
  obtain ⟨i,hi⟩ := weak_or C bal
  have p : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have he : 0 < 1/(4*(m:ℝ)) := by positivity
  have hu : 1/(4*(m:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine le_trans ?_ (Agnostic.dnf (hs i) (Threshold.label (Agnostic.sign (disjoin C))) he hu hd)
  apply Law.prob_mono
  intro h a
  change _ < risk (signed (disjoin C)) h.val at a
  change risk (signed (disjoin C)) (signed (C i)) + _ < risk (signed (disjoin C)) h.val
  rw [show 1/(2*(m:ℝ)) = 2*(1/(4*m)) by ring] at hi
  linarith

end DNF.Intro
