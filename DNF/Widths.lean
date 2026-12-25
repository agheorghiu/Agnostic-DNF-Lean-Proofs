import DNF.Agnostic

/-! An explicit O_d(U) width suffices for the agnostic circuit algorithm.
Here `d` counts the layers above the bottom two. -/
noncomputable section
namespace DNF.Agnostic
open Params Circuit Restriction
variable {n s d r w : ℕ} {ε δ : ℝ}

def wide (d r : ℕ) := 1024*(d+1)^2*(r+1)
def logWide (d r : ℕ) := 10+2*(d+1)+(r+1)

theorem wide_le (d r : ℕ) : wide d r ≤ 2^logWide d r := by
  rw [wide,logWide,pow_add,pow_add,mul_comm 2 (d+1),pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) Nat.lt_two_pow_self.le

theorem width_limit (d r : ℕ) : 64*width (wide d r) ≤ wide d r := by
  have h := Nat.log_le_self 2 (wide d r)
  have e : 128 ≤ wide d r := by
    unfold wide
    nlinarith [show 1 ≤ (d+1)^2*(r+1) by exact Nat.one_le_iff_ne_zero.mpr (by positivity)]
  unfold width; omega

theorem shrink_bound (h : w ≤ 2^r) {D : ℕ} (hd : 1 ≤ D) :
    shrink w D ≤ 2^(6+r) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply bits_le.mpr
  rw [pow_add]
  have hw : (w:ℝ) ≤ 2^r := by exact_mod_cast h
  have dd : (1:ℝ) ≤ D := by exact_mod_cast hd
  exact (div_le_self (by positivity) dd).trans (by norm_num; linarith)

theorem thin_bound (h : w ≤ 2^r) : thin w ≤ 2^(9+r) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply bits_le.mpr
  rw [pow_add]
  norm_num
  exact_mod_cast h

theorem block_limit (d r : ℕ) :
    blocks d (wide d r) ≤ 2^((9+logWide d r)*(d+1)) := by
  rw [Nat.mul_succ,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (thin_bound (wide_le d r)) d)
    ((shrink_bound (wide_le d r) (by unfold width; omega)).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem scale_limit (hs : 1 ≤ s) (he : 0 < ε) :
    scale ε ≤ 2^(3+U s ε) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply bits_le.mpr
  have h : 2*s/ε ≤ (2:ℝ)^U s ε := bits_le.mp le_rfl
  rw [pow_add,div_le_iff₀ he]
  linarith [(div_le_iff₀ he).mp h,show (1:ℝ) ≤ s by exact_mod_cast hs]

theorem accuracy_limit (hs : 1 ≤ s) (he : 0 < ε) :
    amt d (wide d (U s ε)) ε ≤ wide d (U s ε) := by
  let r := U s ε
  refine max_le (width_limit d r) (bits_le.mpr ?_)
  have h : 6+(9+logWide d r)*(d+1)+(3+r)*3 ≤ wide d r := by
    unfold logWide wide
    nlinarith [Nat.zero_le (d*d*r)]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
  rw [pow_add,pow_add]
  have b : (blocks d (wide d r):ℝ) ≤ 2^((9+logWide d r)*(d+1)) := by
    exact_mod_cast block_limit d r
  have a : (scale ε:ℝ) ≤ 2^(3+r) := by exact_mod_cast scale_limit hs he
  rw [pow_mul (2:ℝ) (3+r),show (2:ℝ)^6 = 64 by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 64))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) a _) (by positivity) (by positivity)

theorem size_limit (he : 0 < ε) (hu : ε ≤ 1) : s ≤ 2^U s ε := by
  have h : 2*s/ε ≤ (2:ℝ)^U s ε := bits_le.mp le_rfl
  have h1 := (div_le_iff₀ he).mp h
  have h2 : (s:ℝ) ≤ 2^U s ε := by
    linarith [mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2^U s ε) hu,
      Nat.cast_nonneg (α := ℝ) s]
  exact_mod_cast h2

theorem gates_bound (d : ℕ) (h : s ≤ 2^r) : d*positions s (d+2) ≤ 2^wide d r := by
  have hs : s+1 ≤ 2^(r+1) := by
    rw [pow_succ]
    have : 0 < 2^r := by positivity
    omega
  have ht : d*positions s (d+2) ≤ 2^(d+(3+(d+3)+(r+1)*2)) := by
    rw [pow_add,pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul
      (Nat.mul_le_mul le_rfl Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hs _))
  exact ht.trans (Nat.pow_le_pow_right (by decide) (by
    unfold wide; nlinarith [Nat.zero_le (d*d*r)]))

theorem wide_room (d r : ℕ) : 3+r ≤ wide d r := by
  unfold wide; nlinarith [Nat.zero_le (d*d*r)]

theorem slack (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) (d : ℕ) :
    let w := wide d (U s ε)
    (d:ℝ)*((positions s (d+2):ℝ)*(1/8:ℝ)^(w-1)) ≤ 1/2^amt d w ε := by
  let w := wide d (U s ε)
  have hw := wide_room d (U s ε)
  have hx := accuracy_limit (d := d) hs he
  have h : (d:ℝ)*positions s (d+2) ≤ 2^w := by
    exact_mod_cast gates_bound d (size_limit he hu)
  dsimp only
  rw [← mul_assoc,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← pow_add,show (8:ℝ) = 2^3 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by unfold w; omega)

/-- Agnostic circuit theorem with all parameter choices supplied. -/
theorem agnostic_ac {f : Pred n} (hs : 1 ≤ s) (hf : Computes s (d+2) f)
    (y : Score (Word n)) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    (algorithm d (wide d (U s ε)) y ε δ).prob
      (fun z => risk y.val (signed f)+ε < risk y.val z.val) ≤ δ := by
  have := wide_room d (U s ε)
  exact circuits hf (by omega) (by omega) (slack hs he hu d) y he hu hd

end DNF.Agnostic
