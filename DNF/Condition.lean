import DNF.Representations

/-! Conditional distributions on finite fibers, including zero-probability
fibers. Only the analysis needs to know the split of a restriction into
two successive masks. -/
noncomputable section
open Finset
namespace DNF
namespace Law
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem atoms (μ : Law X) (f : X → ℝ) :
    μ.avg f = ∑ x, μ.prob (· = x) * f x := by
  simp only [prob_event,← Law.mul,← Law.sum]
  apply Law.congr
  intro x
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp
  · intro y _ ne; simp [Ne.symm ne]

variable (μ : Law X) (g : X → Y)
def part (y : Y) (x : X) := μ.prob (· = x) * event (g x = y)
omit [Fintype X] [Fintype Y] in
theorem part_pos (y : Y) (x : X) : 0 ≤ part μ g y x :=
  mul_nonneg (μ.prob_nonneg _) (event_nonneg _)

def total (y : Y) := ∑ x, μ.part g y x

variable [Nonempty X]
def given (y : Y) : Law X :=
  if h : 0 < μ.total g y then
    weighted (fun x => μ.part g y x / μ.total g y)
      (fun x => div_nonneg (μ.part_pos _ _ _) h.le)
      (by simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ h.ne')
  else point (Classical.arbitrary X)

omit [Fintype Y] in
theorem given_avg (y : Y) (f : X → ℝ) :
    μ.total g y * (μ.given g y).avg f = ∑ x, μ.part g y x * f x := by
  unfold given
  split
  · rename_i h
    simp only [weighted,mul_sum,← mul_assoc,mul_div_cancel₀ _ h.ne']
  · rename_i h
    have zero : μ.total g y = 0 :=
      le_antisymm (not_lt.mp h) (sum_nonneg fun _ _ => μ.part_pos _ _ _)
    rw [zero,zero_mul]
    symm
    refine sum_eq_zero fun x hx => ?_
    have hx' : μ.part g y x ≤ μ.total g y :=
      single_le_sum (fun a _ => μ.part_pos g y a) hx
    rw [le_antisymm (hx'.trans_eq zero) (μ.part_pos _ _ _), zero_mul]

theorem disintegrate (k : Y → X → ℝ) :
    μ.avg (fun x => (μ.given g (g x)).avg (k (g x))) =
      μ.avg (fun x => k (g x) x) := by
  have e (f : Y → ℝ) : μ.avg (fun x => f (g x)) = ∑ y, μ.total g y * f y := by
    rw [μ.atoms]
    simp only [total,part,sum_mul]
    rw [sum_comm (s := (univ : Finset Y))]
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single_of_mem (g x) (mem_univ _)]
    · simp
    · intro y _ ne; simp [Ne.symm ne]
  rw [e (fun y => (μ.given g y).avg (k y)),μ.atoms]
  simp_rw [μ.given_avg]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (g x) (mem_univ _)]
  · simp [part]
  · intro y _ ne; simp [part,Ne.symm ne]

end Law
open Switch Restriction
variable {n : ℕ} {p q : Rate} {Q R : (Word n → ℝ) → Prop}
  {M ξ A E : ℝ} {f : Word n → ℝ}

/-- Auxiliary randomness used in the first representation may depend on
the first mask. Its choices precede the second independent restriction. -/
theorem OnLines.compose (h : OnLines p Q f M ξ)
    (step : ∀ g, Q g → Approx q R g A E) (ha : 0 ≤ A) (he : 0 ≤ E) :
    OnLines (p.times q) R f (M*A) (M*E+ξ) := by
  classical
  obtain ⟨r,hw,herr⟩ := h
  let First := fun x => Rep Q (f ∘ complete x)
  have k (x) (a : First x) := a.refine_on step
  unfold Approx at k
  choose rep wh eh using k
  let Ω := Mask n × Mask n
  let μ := (p.coin n).bind fun x => (q.coin n).map (Prod.mk x)
  let split := fun z : Ω => overlay z.1 z.2
  let Part := fun s => Rep R (f ∘ complete s)
  have eq (z : Ω) : Rep R ((f ∘ complete z.1) ∘ complete z.2) = Part (split z) := by
    simp only [Part,split,Function.comp_def,complete_overlay]
  let lift := fun (z : Ω) (a : First z.1) => cast (eq z) (rep z.1 a z.2)
  let choose := fun s (z : Ω) (a : First z.1) => if e : split z = s then
    cast (congrArg Part e) (lift z a) else Circuit.empty R (f ∘ complete s)
  let laws := fun s => (μ.given split s).bind fun z => (r z.1).map (choose s z)
  have exchange (g : ∀ s, Part s → ℝ) :
      ((p.times q).coin n).avg (fun s => (laws s).avg (g s)) =
        (p.coin n).avg (fun x => (r x).avg fun a =>
          (q.coin n).avg fun y => g (split (x,y)) (lift (x,y) a)) := by
    rw [Rate.combine]
    refine Eq.trans (μ.disintegrate split (fun s z => (r z.1).avg fun a => g s (choose s z a))) ?_
    simp only [μ,Law.avg_bind,Law.avg_map,choose,dif_pos rfl,cast_eq]
    apply Law.congr
    intro x
    -- The second mask has finite support, so it commutes with any first-stage law.
    simp only [(q.coin n).atoms,(r x).sum,(r x).scale]
  have invariant {u v : Word n → ℝ} (e : Rep R u = Rep R v) (hu : u = v) (a : Rep R u) :
      (cast e a).weight = a.weight ∧ (cast e a).err = a.err := by
    subst v; exact ⟨rfl,rfl⟩
  have inv (z : Ω) (a : First z.1) : (lift z a).weight = (rep z.1 a z.2).weight ∧
      (lift z a).err = (rep z.1 a z.2).err :=
    invariant (eq z) (by simp [split,Function.comp_def,complete_overlay]) _
  refine ⟨laws,?_,?_⟩
  · rw [exchange (fun _ => Rep.weight)]
    simp only [fun z a => (inv z a).1]
    refine ((p.coin n).mono (fun x => (r x).mono (wh x))).trans ?_
    simp only [Law.mul]
    exact mul_le_mul_of_nonneg_right hw ha
  · rw [exchange (fun _ e => l1 e.err)]
    simp only [fun z a => (inv z a).2]
    refine ((p.coin n).mono (fun x => (r x).mono (eh x))).trans ?_
    simp only [Law.add,Law.mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hw he) herr

theorem Approx.compose (h : Approx p Q f M ξ)
    (step : ∀ g, Q g → Approx q R g A E) (ha : 0 ≤ A) (he : 0 ≤ E) :
    OnLines (p.times q) R f (M*A) (M*E+ξ) :=
  h.lines.compose step ha he

end DNF
