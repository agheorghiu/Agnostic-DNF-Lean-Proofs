import DNF.Certified

/-! The parity threshold exponent with absolute constants. The number
of blocks absorbs the depth dependence of the Fourier bound. -/
noncomputable section
namespace DNF.Cost
open Circuit Switch Threshold Params

theorem thin_lower (w : ℕ) : 512*w ≤ thin w := by
  exact_mod_cast (show (512:ℝ)*w ≤ thin w from round _)

theorem threshold_scale {s : ℕ} (d : ℕ) (hs : 1 ≤ s) {W ε : ℝ}
    (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) :
    let b := beta (positions s (d+2)) (d+1)
    L s ^ (d+1) ≤ b ∧ b ≤ G d * L s ^ (d+1) ∧ K d ≤ (b:ℝ) ∧
      b * precision b d W ε ≤ 2*b*bits (2*b*W/ε) := by
  let m := positions s (d+2)
  let w := residualDepth m
  let b := beta m (d+1)
  obtain ⟨lo,hi⟩ := residual hs d
  have h : 2 ≤ w := wide_enough s (d+2)
  have t : 512 ≤ thin 1 := by simpa using thin_lower 1
  have u : 512 ≤ thin w := (Nat.le_mul_of_pos_right _ (by omega : 0 < w)).trans (thin_lower w)
  have l : L s ≤ thin w := lo.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans (thin_lower w))
  have e : 2^(14+d) ≤ b := by
    refine le_trans ?_ (Nat.mul_le_mul t (Nat.pow_le_pow_left u (d+1)))
    rw [show (512:ℕ) = 2^9 from rfl,← pow_mul,← pow_add]
    exact pow2 (by omega)
  have ge : (2:ℝ)^(14+d) ≤ b := by exact_mod_cast e
  refine ⟨(Nat.pow_le_pow_left l _).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _)),
    (blocks_main h lo hi).2,?_,?_⟩
  · refine le_trans ?_ ge
    rw [K,pow_add _ 14 d,pow_succ]
    linarith [show 0 ≤ (2:ℝ)^d by positivity]
  · have e' : (2:ℝ)^(14+d) ≤ 2*b*W/ε := by
      refine ge.trans ((le_div_iff₀ he).mpr ?_)
      nlinarith [show 0 ≤ (b:ℝ) by positivity]
    have p : 14+d ≤ bits (2*b*W/ε) :=
      (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (e'.trans (bits_le.mp le_rfl))
    have a := (threshold 0 d (NeZero.pos b) hw he hu (by norm_num : (0:ℝ) < 1)).2
    change b * precision b d W ε ≤ 2*b*bits (2*b*W/ε)
    rw [mul_comm 2 b,mul_assoc,two_mul]
    exact Nat.mul_le_mul_left _ (a.trans (Nat.add_le_add_right p _))

end DNF.Cost
