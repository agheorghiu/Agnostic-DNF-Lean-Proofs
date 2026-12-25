import DNF.UniformLength
import Mathlib.Data.Rat.Lemmas

/-! Encoding a real accuracy request by a binary precision. The learner
can be given the reciprocal of a power of two for either tolerance and
a power of two for the weight bound. -/
noncomputable section
namespace DNF.Uniform
open Cost Params

def high (t : ℕ) : ℚ := ((2^t : ℕ) : ℚ)
def low (t : ℕ) : ℚ := (high t)⁻¹
def upper (x : ℝ) : ℚ := high (bits x)
def lower (x : ℝ) : ℚ := low (bits (1/x))

theorem high_cast (t : ℕ) : (high t : ℝ) = 2^t := by simp [high]
theorem low_cast (t : ℕ) : (low t : ℝ) = 1/2^t := by rw [low,Rat.cast_inv,high_cast,one_div]
theorem powerBits (t : ℕ) : bits ((2:ℝ)^t) = t := by
  apply le_antisymm (bits_le.mpr le_rfl)
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (bits_le.mp le_rfl)
theorem high_bits (t : ℕ) : bits (high t:ℝ) = t := by rw [high_cast,powerBits]
theorem low_bits (t : ℕ) : bits (1/(low t:ℝ)) = t := by
  rw [low_cast,one_div_div,div_one,powerBits]
theorem high_length (t : ℕ) : Public.height (high t) ≤ bits (high t:ℝ)+1 := by
  rw [high_bits,Public.height,high,Rat.num_natCast,Rat.den_natCast,Int.toNat_natCast]
  exact max_le (c2 (by rw [pow_succ]; have := Nat.two_pow_pos t; omega))
    ((lg_le _).trans (by omega))
theorem low_length (t : ℕ) : Public.height (low t) ≤ bits (1/(low t:ℝ))+1 := by
  rw [low_bits,Public.height,low,high,Rat.inv_natCast_num_of_pos (Nat.two_pow_pos t),
    Rat.inv_natCast_den_of_pos (Nat.two_pow_pos t)]
  exact max_le ((lg_le _).trans (by simp))
    (c2 (by rw [pow_succ]; have := Nat.two_pow_pos t; omega))

theorem rounding {x : ℝ} (h : 1 ≤ x) : x ≤ (upper x:ℝ) ∧ (upper x:ℝ) ≤ 2*x := by
  rw [upper,high_cast]
  refine ⟨bits_le.mp le_rfl,?_⟩
  cases e : bits x with
  | zero => rw [pow_zero]; linarith
  | succ t =>
    have k : ¬bits x ≤ t := by omega
    rw [bits_le] at k
    rw [pow_succ]; linarith

theorem lowering {x : ℝ} (h : 0 < x) (a : x ≤ 1) :
    0 < (lower x:ℝ) ∧ (lower x:ℝ) ≤ x ∧ 1/(lower x:ℝ) ≤ 2*(1/x) := by
  have t := rounding (show 1 ≤ 1/x by rw [le_div_iff₀ h]; simpa)
  rw [lower,low_cast,one_div_div,div_one]
  rw [upper,high_cast] at t
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ h).mp t.1),t.2⟩

theorem lower_bits (x : ℝ) : bits (1/(lower x:ℝ)) = bits (1/x) := low_bits _
theorem upper_one : upper 1 = 1 := by simp [upper,high,bits_one]

theorem twice_bits {x y : ℝ} (h : x ≤ 2*y) : bits x ≤ bits y + 1 := by
  apply bits_le.mpr
  rw [pow_succ,mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (bits_le.mp le_rfl) (by norm_num))

theorem roundedU (s : ℕ) {ε : ℝ} (h : 0 < ε) (a : ε ≤ 1) :
    Agnostic.U s (lower ε) ≤ Agnostic.U s ε + 1 := by
  apply twice_bits
  have t := mul_le_mul_of_nonneg_left (lowering h a).2.2 (by positivity : (0:ℝ) ≤ 2*s)
  convert t using 1 <;> ring

theorem roundedMargin {ε W : ℝ} (h : 0 < ε) (a : ε ≤ 1) (w : 1 ≤ W)
    {c : ℝ} (p : 0 ≤ c) :
    bits (c*(upper W:ℝ)/(lower ε:ℝ)) ≤ bits (c*W/ε) + 2 := by
  have t := mul_le_mul (mul_le_mul_of_nonneg_left (rounding w).2 p)
    (lowering h a).2.2 (by have := (lowering h a).1; positivity) (by positivity)
  apply bits_le.mpr
  rw [pow_add,mul_comm _ ((2:ℝ)^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bits_le.mp le_rfl) (by norm_num))
  convert t using 1 <;> ring
end DNF.Uniform
