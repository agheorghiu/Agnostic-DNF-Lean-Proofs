import DNF.Sampling
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Ternary restrictions. In this file β is the probability of fixing a
bit, so `1-β` is the paper's free probability. -/
noncomputable section
open Finset Real
namespace DNF

def event (p : Prop) : ℝ := by classical exact if p then 1 else 0

@[simp] theorem event_true {p : Prop} (h : p) : event p = 1 := by simp [event, h]
@[simp] theorem event_false {p : Prop} (h : ¬p) : event p = 0 := by simp [event, h]
theorem event_nonneg (p : Prop) : 0 ≤ event p := by unfold event; split <;> simp
theorem event_le (p : Prop) : event p ≤ 1 := by unfold event; split <;> simp
theorem prob_event {X : Type} (μ : Law X) (p : X → Prop) :
    μ.prob p = μ.avg (fun x => event (p x)) := rfl

theorem prob_disjoint {X I : Type} [Fintype I] (μ : Law X) (p : I → X → Prop)
    (h : ∀ x i j, p i x → p j x → i = j) : ∑ i, μ.prob (p i) ≤ 1 := by
  simp only [prob_event]
  rw [← Law.sum]
  apply Law.le
  intro x
  by_cases he : ∃ i, p i x
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => event_false
      (fun hp => hj (h x j i hp hi)))]
    exact event_le _
  push_neg at he
  simp [he]

theorem prod_event {I : Type} [Fintype I] (p : I → Prop) :
    ∏ i, event (p i) = event (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · simp [h]
  rw [event_false h]
  push_neg at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (event_false hi)

/-- Expectation after a coordinatewise deterministic operation can be
calculated from its one-coordinate preimage weights. -/
theorem product_map {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (w : I → X → ℝ) (T : I → X → Y) (g : (I → Y) → ℝ) :
    (∑ x : I → X, (∏ i, w i (x i)) * g (fun i => T i (x i))) =
    ∑ y : I → Y, (∏ i, ∑ b, w i b * event (T i b = y i)) * g y := by
  classical
  simp_rw [Fintype.prod_sum (fun i b => w i b * event (T i b = _)), sum_mul,
    prod_mul_distrib, prod_event]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (fun i => T i (x i)) (mem_univ _)]
  · simp
  · intro y _ hy
    rw [event_false (fun h => hy (funext h).symm), mul_zero, zero_mul]

namespace Restriction
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Mask (n : ℕ) := Fin n → Option Bool
variable {n : ℕ} {β : ℝ}

def agrees (r : Mask n) (x : Word n) := ∀ i b, r i = some b → x i = b
def useful (p : Word n → Prop) (r : Mask n) := ∃ x, agrees r x ∧ p x

def wt (β : ℝ) : Option Bool → ℝ
  | none => 1-β
  | some _ => β/2

theorem wt_pos (h : 0 ≤ β) (hu : β ≤ 1) : ∀ b, 0 ≤ wt β b
  | none => sub_nonneg.mpr hu
  | some _ => div_nonneg h (by norm_num)

theorem wt_sum (β : ℝ) : ∑ b, wt β b = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]; simp [wt]

def law (h : 0 ≤ β) (hu : β ≤ 1) (n : ℕ) : Law (Mask n) :=
  (Law.weighted (wt β) (wt_pos h hu) (wt_sum β)).iid n

theorem density (h : 0 ≤ β) (hu : β ≤ 1) (g : Mask n → ℝ) :
    (law h hu n).avg g = ∑ r, (∏ i, wt β (r i)) * g r := by
  induction n with
  | zero =>
    simp [law, Law.iid, Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Option Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    change (∑ b, wt β b * (law h hu n).avg (fun v => g (e (b,v)))) = _
    simp_rw [ih, mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun v _ => by
      rw [Fin.prod_univ_succ]
      simp [e, Fin.consEquiv_apply, mul_assoc]

def cons {X : Type} (x : X) (v : Fin n → X) : Fin (n+1) → X :=
  Fin.cons (α := fun _ => X) x v

theorem split_mean (p : Word (n+1) → Prop) :
    (uniform _).prob p = ((uniform (Word n)).prob (fun x => p (cons true x)) +
      (uniform (Word n)).prob (fun x => p (cons false x))) / 2 := by
  rw [prob_event, ← uniform_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), uniform_prod]
  change ((∑ b : Bool, (uniform _).prob (fun x : Word n => p (cons b x))) /
    Fintype.card Bool) = _
  simp [Fintype.sum_bool]

theorem agree_cons {r : Mask n} {x : Word n} (h : agrees r x)
    {u : Option Bool} {b : Bool} (k : ∀ c, u = some c → b = c) :
    agrees (cons u r) (cons b x) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [cons] using k
  | succ j => simpa [cons] using h j

private theorem tangent {x y : ℝ} (h : 0 < β) (hu : β ≤ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hle : y ≤ x) :
    ((x+y)/2)^β ≤ (1-β)*x^β + β/2*x^β + β/2*y^β := by
  rcases hx.eq_or_lt with e|hx
  · have := le_antisymm (hle.trans e.ge) hy
    simp [← e, this, zero_rpow h.ne']
  let z := y/x
  have hz : 0 ≤ z := div_nonneg hy hx.le
  have hz' : z ≤ 1 := (div_le_one hx).mpr hle
  have hpow : z ≤ z^β := by
    rcases hz.eq_or_lt with e|e
    · simp [← e, zero_rpow h.ne']
    simpa using rpow_le_rpow_of_exponent_ge e hz' hu
  have ht := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ (z-1)/2 by linarith) h.le hu
  have h1 : (x+y)/2 = x*(1 + (z-1)/2) := by
    have k : x*z = y := mul_div_cancel₀ _ hx.ne'
    linarith
  have h2 : x*z = y := mul_div_cancel₀ _ hx.ne'
  rw [h1, Real.mul_rpow hx.le (by linarith : 0 ≤ 1 + (z-1)/2)]
  have hm := mul_le_mul_of_nonneg_left ht (rpow_nonneg hx.le β)
  have he : y^β = x^β*z^β := by rw [← Real.mul_rpow hx.le hz, h2]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg h.le (rpow_nonneg hx.le β))]

theorem projection (h : 0 < β) (hu : β ≤ 1) (p : Word n → Prop) :
    ((uniform _).prob p)^β ≤ (law h.le hu n).prob (useful p) := by
  induction n with
  | zero =>
    by_cases he : ∃ x, p x
    · obtain ⟨x,hx⟩ := he
      have ha (v : Word 0) : p v := Subsingleton.elim x v ▸ hx
      have hb (r : Mask 0) : useful p r := ⟨x, fun i => Fin.elim0 i, hx⟩
      simp [prob_event, ha, hb, Law.const]
    · push_neg at he
      simp only [prob_event (uniform _), event_false (he _), Law.const, zero_rpow h.ne']
      exact Law.prob_nonneg _ _
  | succ n ih =>
    let A := fun b : Bool => (uniform (Word n)).prob (fun x => p (cons b x))
    let U := fun b => (law h.le hu n).prob (fun r => useful p (cons b r))
    have bound (b : Bool) (u : Option Bool) (k : ∀ c, u = some c → b = c) :
        (A b)^β ≤ U u := by
      apply le_trans (ih (fun x => p (cons b x)))
      apply Law.prob_mono
      rintro r ⟨x,hx,hp⟩
      exact ⟨cons b x, agree_cons hx k, hp⟩
    have ha (b : Bool) : 0 ≤ A b := Law.prob_nonneg _ _
    have hh (b : Bool) := mul_le_mul_of_nonneg_left (bound b (some b) (by simp))
      (div_nonneg h.le (by norm_num : (0:ℝ) ≤ 2))
    have hf (b : Bool) := mul_le_mul_of_nonneg_left (bound b none (by simp))
      (sub_nonneg.mpr hu)
    rw [split_mean]
    change ((A true + A false)/2)^β ≤ ∑ b, wt β b * U b
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [wt]
    rcases le_total (A false) (A true) with k|k
    · linarith [tangent h hu (ha true) (ha false) k, hh true, hh false, hf true]
    · rw [add_comm (A true)]
      linarith [tangent h hu (ha false) (ha true) k, hh true, hh false, hf false]

end Restriction
end DNF
