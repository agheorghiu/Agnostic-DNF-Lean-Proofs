import DNF.Sampling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The two-sided Hoeffding bound for the common validation sample.
The log moment generating function of a 0/1 loss has second derivative
at most 1/4, including for a point mass. -/
noncomputable section
open Finset Real
namespace DNF

theorem bernoulli_exp {p t : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (ht : 0 ≤ t) :
    p * exp t + (1-p) ≤ exp (p*t + t^2/8) := by
  let a := fun x => p * exp x
  let b := fun x => a x + (1-p)
  have pos (x : ℝ) : 0 < b x := by
    rcases eq_or_lt_of_le hp with h|h
    · simp [b, a, ← h]
    · exact add_pos_of_pos_of_nonneg (mul_pos h (exp_pos _)) (sub_nonneg.mpr hq)
  have da (x : ℝ) : HasDerivAt a (a x) x := (hasDerivAt_exp x).const_mul p
  have db (x : ℝ) : HasDerivAt b (a x) x := (da x).add_const _
  let d := fun x => p + x/4 - a x/b x
  have dd (x : ℝ) : HasDerivAt d (1/4 - (a x*b x - a x*a x)/(b x)^2) x :=
    (((hasDerivAt_id' x).div_const 4).const_add p).sub ((da x).div (db x) (pos x).ne')
  have mono : Monotone d := by
    apply monotone_of_deriv_nonneg (fun x => (dd x).differentiableAt)
    intro x
    rw [(dd x).deriv, sub_nonneg, div_le_iff₀ (pow_pos (pos x) _)]
    rw [← sub_nonneg, show (1:ℝ)/4 * b x ^ 2 - (a x*b x - a x*a x) =
      (b x - 2*a x)^2/4 by ring]
    positivity
  let g := fun x => p*x + x^2/8 - log (b x)
  have dg (x : ℝ) : HasDerivAt g (d x) x := by
    convert (((hasDerivAt_id' x).const_mul p).add
      (((hasDerivAt_id' x).pow 2).div_const 8)).sub ((db x).log (pos x).ne') using 1
    dsimp [d]; ring
  have gd : Differentiable ℝ g := fun x => (dg x).differentiableAt
  have mg : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) gd.continuous.continuousOn gd.differentiableOn
    intro x hx
    have h : 0 ≤ x := interior_subset hx
    rw [(dg x).deriv]
    simpa [d, b, a] using mono h
  have h := mg (Set.left_mem_Ici) (Set.mem_Ici.mpr ht) ht
  apply (log_le_iff_le_exp (pos t)).mp
  simpa [g, b, a, sub_nonneg] using h

namespace Law
variable {X : Type*} (μ : Law X) {f : X → ℝ}

def Binary (f : X → ℝ) := ∀ x, f x = 0 ∨ f x = 1

def UnitRange (f : X → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem mgf (hf : UnitRange f) {t : ℝ} (ht : 0 ≤ t) :
    μ.avg (fun x => exp (t*f x)) ≤ exp (μ.avg f*t + t^2/8) := by
  have h0 : 0 ≤ μ.avg f := μ.ge fun x => (hf x).1
  have h1 : μ.avg f ≤ 1 := μ.le fun x => (hf x).2
  have e (x : X) : exp (t*f x) ≤ f x * exp t + (1-f x) := by
    simpa [smul_eq_mul, mul_comm t (f x)] using convexOn_exp.2 (Set.mem_univ t)
      (Set.mem_univ 0) (hf x).1 (sub_nonneg.mpr (hf x).2) (by ring)
  refine (μ.mono e).trans ?_
  rw [μ.add, μ.mul, μ.sub, μ.const]
  exact bernoulli_exp h0 h1 ht

def sampleAvg {n : ℕ} (f : X → ℝ) (v : Fin n → X) := (∑ i, f (v i))/(n:ℝ)

theorem upper_tail (hf : UnitRange f) (n : ℕ) [NeZero n] {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (μ.iid n).prob (fun v => μ.avg f + ξ ≤ sampleAvg f v) ≤ exp (-2*n*ξ^2) := by
  let t := 4*ξ
  let M := fun v : Fin n → X => exp (t * ∑ i, f (v i))
  let T := exp (t*((μ.avg f+ξ)*n))
  have hT : 0 < T := exp_pos _
  have ht : 0 ≤ t := by unfold t; positivity
  have hn : (0:ℝ)<n := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : (μ.iid n).avg M ≤ exp ((n:ℝ)*(μ.avg f*t+t^2/8)) := by
    simp only [M, Finset.mul_sum, exp_sum]
    rw [μ.independent (fun (_ : Fin n) x => exp (t*f x)), prod_const,
      card_univ, Fintype.card_fin, exp_nat_mul]
    exact pow_le_pow_left₀ (μ.ge fun _ => (exp_pos _).le) (μ.mgf hf ht) _
  apply le_of_mul_le_mul_left _ hT
  calc
    _ ≤ T * (μ.iid n).prob (fun v => T ≤ M v) := by
      refine mul_le_mul_of_nonneg_left ((μ.iid n).prob_mono fun v hv => ?_) hT.le
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp hv) ht)
    _ ≤ _ := by
      refine ((μ.iid n).markov (fun v => (exp_pos _).le : ∀ v, 0 ≤ M v) T).trans (hm.trans_eq ?_)
      unfold T
      rw [← exp_add]
      congr 1
      unfold t
      ring

theorem hoeffding (hf : UnitRange f) (n : ℕ) [NeZero n] {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (μ.iid n).prob (fun v => ξ < |sampleAvg f v - μ.avg f|) ≤ 2*exp (-2*n*ξ^2) := by
  let g := fun x => 1 - f x
  have hg : UnitRange g := fun x => ⟨sub_nonneg.mpr (hf x).2,sub_le_self _ (hf x).1⟩
  have hμ : μ.avg g = 1 - μ.avg f := by unfold g; rw [μ.sub, μ.const]
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have eq (v : Fin n → X) : sampleAvg g v = 1 - sampleAvg f v := by
    simp [sampleAvg, g, sum_sub_distrib, sub_div, hn]
  rw [two_mul]
  refine le_trans ?_ (add_le_add (μ.upper_tail hf n hξ) (μ.upper_tail hg n hξ))
  refine le_trans ?_ ((μ.iid n).union_le _ _)
  apply prob_mono
  intro v hv
  rw [hμ, eq]
  rcases lt_abs.mp hv with h|h
  · left; linarith
  · right; linarith

theorem validation {I : Type*} [Fintype I] (g : I → X → ℝ) (hg : ∀ i, UnitRange (g i))
    (n : ℕ) [NeZero n] {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (μ.iid n).prob (fun v => ∃ i, ξ < |sampleAvg (g i) v - μ.avg (g i)|) ≤
      2 * (Fintype.card I : ℝ) * exp (-2*n*ξ^2) := by
  refine ((μ.iid n).union_bound (fun i v => ξ < |sampleAvg (g i) v - μ.avg (g i)|)).trans ?_
  refine (sum_le_sum (fun i _ => μ.hoeffding (hg i) n hξ) (s := univ)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end Law
end DNF
