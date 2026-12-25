import DNF.Law
import Mathlib.Data.Fintype.Pi

/-! Walsh analysis on finite cubes. An index is itself a bit vector. Grouping
bits into blocks corresponds to taking tensor products of the sign matrix. -/
noncomputable section
open Finset
namespace DNF
variable {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype Y] [Nonempty Y] [DecidableEq Y]

structure Walsh (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] where
  χ : X → X → ℝ
  dc : X
  one : ∀ x, χ dc x = 1
  unit : ∀ s x, |χ s x| = 1
  symm : ∀ s x, χ s x = χ x s
  orth : ∀ s t, corr (χ s) (χ t) = if s = t then 1 else 0

namespace Walsh
variable (W : Walsh X)

def bit : Walsh Bool where
  χ s x := if s && x then -1 else 1
  dc := false
  one _ := rfl
  unit s x := by cases s <;> cases x <;> norm_num
  symm s x := by cases s <;> cases x <;> rfl
  orth s t := by cases s <;> cases t <;> norm_num [corr, uniform, Fintype.sum_bool]

omit [DecidableEq X] in
theorem coeff_tensor {I : Type} [Fintype I] [DecidableEq I] (f g : I → X → ℝ) :
    corr (fun x : I → X => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i)) =
      ∏ i, corr (f i) (g i) := by
  simp only [corr, ← prod_mul_distrib]
  exact uniform_pi (fun i x => f i x * g i x)

def power (I : Type) [Fintype I] [DecidableEq I] : Walsh (I → X) where
  χ s x := ∏ i, W.χ (s i) (x i)
  dc _ := W.dc
  one x := by simp [W.one]
  unit s x := by simp [abs_prod, W.unit]
  symm s x := prod_congr rfl fun _ _ => W.symm _ _
  orth s t := by
    rw [coeff_tensor (fun i => W.χ (s i)) (fun i => W.χ (t i))]
    by_cases h : s = t
    · subst t; simp [W.orth]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [if_neg h]
      exact prod_eq_zero (mem_univ i) (by simp [W.orth, hi])

def cube (n : ℕ) := bit.power (Fin n)

def pair (V : Walsh Y) : Walsh (X × Y) where
  χ s x := W.χ s.1 x.1 * V.χ s.2 x.2
  dc := (W.dc, V.dc)
  one x := by simp [W.one, V.one]
  unit s x := by simp [abs_mul, W.unit, V.unit]
  symm s x := by rw [W.symm s.1, V.symm s.2]
  orth s t := by
    have eq : corr (fun x : X × Y => W.χ s.1 x.1 * V.χ s.2 x.2)
        (fun x => W.χ t.1 x.1 * V.χ t.2 x.2) =
        corr (W.χ s.1) (W.χ t.1) * corr (V.χ s.2) (V.χ t.2) := by
      unfold corr
      rw [uniform_prod, ← Law.mul]
      apply Law.congr
      intro x
      rw [← Law.scale]
      exact Law.congr _ fun y => by ring
    rw [eq, W.orth, V.orth]
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all

def hat (f : X → ℝ) (s : X) := corr f (W.χ s)
def mass (f : X → ℝ) := ∑ s, |W.hat f s|

theorem hat_dc (f : X → ℝ) : W.hat f W.dc = (uniform X).avg f := by
  simp [hat, corr, W.one]

theorem hat_one (s : X) :
    W.hat (fun _ => 1) s = if W.dc = s then 1 else 0 := by
  rw [← W.orth]
  simp [hat, corr, W.one]

theorem hat_bound (f : X → ℝ) (s : X) : |W.hat f s| ≤ l1 f := by
  rw [hat, corr_comm]
  exact corr_bound (fun x => (W.unit s x).le) _

theorem inverse (f : X → ℝ) (x : X) :
    ∑ s, W.hat f s * W.χ s x = f x := by
  simp only [hat, corr, ← Law.mul, ← Law.sum]
  have h (y : X) :
      ∑ s, f y * W.χ s y * W.χ s x =
        f y * (if y = x then (Fintype.card X : ℝ) else 0) := by
    have hxy := W.orth y x
    simp only [corr, uniform, div_eq_iff (show (Fintype.card X : ℝ) ≠ 0 by positivity)]
      at hxy
    simp_rw [mul_assoc, W.symm _ y, W.symm _ x]
    rw [← Finset.mul_sum, hxy]
    split <;> simp
  simp only [h, uniform]
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [mul_ite, hc]

theorem parseval (f g : X → ℝ) :
    corr f g = ∑ s, W.hat f s * W.hat g s := by
  conv_lhs =>
    unfold corr
    arg 2
    ext x
    lhs
    rw [← W.inverse f x]
  simp only [Finset.sum_mul, Law.sum, mul_assoc, Law.scale, hat, corr]
  exact sum_congr rfl fun s _ => congrArg _ (corr_comm (W.χ s) g)

theorem energy (f : X → ℝ) :
    ∑ s, W.hat f s ^ 2 = (uniform X).avg (fun x => f x ^ 2) := by
  simp only [sq]
  exact (W.parseval f f).symm

theorem corr_mass {y : X → ℝ} {τ : ℝ} (hy : ∀ s, |W.hat y s| ≤ τ) (p : X → ℝ) :
    |corr p y| ≤ τ * W.mass p := by
  rw [W.parseval, mass, mul_comm, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hy s) (abs_nonneg _)

theorem hat_pair (V : Walsh Y) (f : X × Y → ℝ) (s : X) (t : Y) :
    V.hat (fun z => W.hat (fun x => f (x,z)) s) t = (W.pair V).hat f (s,t) := by
  unfold hat corr
  rw [uniform_prod, uniform_comm (uniform Y)
    (fun x y => f (x,y) * (W.pair V).χ (s,t) (x,y))]
  simp only [pair, ← Law.mul, mul_assoc]

theorem restrict_hat (V : Walsh Y) (f : X × Y → ℝ) (s : X) (z : Y) :
    W.hat (fun x => f (x,z)) s =
      ∑ t, (W.pair V).hat f (s,t) * V.χ t z := by
  simp_rw [← W.hat_pair V]
  exact (V.inverse (fun z => W.hat (fun x => f (x,z)) s) z).symm

theorem restrict_energy (V : Walsh Y) (f : X × Y → ℝ) (s : X) :
    (uniform Y).avg (fun z => W.hat (fun x => f (x,z)) s ^ 2) =
      ∑ t, (W.pair V).hat f (s,t) ^ 2 := by
  simp_rw [← W.hat_pair V]
  exact (V.energy _).symm

end Walsh
end DNF
