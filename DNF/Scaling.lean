import DNF.Arrays

/-! Dependence on the width parameter, with discrete logarithms.
`lg w = ceil(log₂(w+1))`. Clearing the denominator keeps the tradeoff
valid even when the expression divided by the logarithm is not integral. -/
noncomputable section
namespace DNF.Cost
open Params
variable {w r a d l k u b s : ℕ} {ε : ℝ}

theorem log_compare (w : ℕ) : lg w ≤ Nat.log 2 w+1 ∧ Nat.log 2 w ≤ lg w := by
  exact ⟨c2 (Nat.lt_pow_succ_log_self (by decide) _),
    (Nat.log_le_clog _ _).trans (Nat.clog_mono_right _ (Nat.le_succ _))⟩

theorem log_width (hw : 2 ≤ w) :
    lg w ≤ 576*width w ∧ width w ≤ 2*lg w := by
  obtain ⟨a,b⟩ := log_compare w
  have := lg_pos (show 1 ≤ w by omega)
  unfold width; omega

theorem scale_log (h : w ≤ a*r) (hr : 1 ≤ r) :
    lg w ≤ (a+2)*lg r := by
  have e := c2 (more (times (Nat.lt_two_pow_self (n := a)).le (lg_bound r)))
  have k : lg w ≤ a+lg r+1 := (Nat.clog_mono_right 2 (Nat.add_le_add_right h 1)).trans e
  nlinarith [lg_pos hr]

theorem narrow (hw : 2 ≤ w) : shrink w (width w)*lg w ≤ 80000*w := by
  obtain ⟨hd,ht⟩ := width_range hw
  have p : (0:ℝ) < width w := by positivity
  have k := round_bound (by positivity : (0:ℝ)<64*w/width w)
  have e : (shrink w (width w):ℝ)*width w ≤ 130*w := by
    have m := mul_le_mul_of_nonneg_right k p.le
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ p.ne'] at m
    unfold shrink; linarith [show (width w:ℝ) ≤ w by exact_mod_cast ht]
  have h : shrink w (width w)*width w ≤ 130*w := by exact_mod_cast e
  nlinarith [Nat.mul_le_mul_left (shrink w (width w)) (log_width hw).1]

theorem thin_count (hw : 1 ≤ w) : thin w ≤ 1026*w := by
  have h : (thin w:ℝ) ≤ 1026*w := by
    unfold thin
    linarith [round_bound (by positivity : (0:ℝ) < 512*w),
      show (1:ℝ) ≤ w by exact_mod_cast hw]
  exact_mod_cast h

theorem blocks_count (d : ℕ) (hw : 2 ≤ w) :
    Agnostic.blocks d w * lg w ≤ 1026^d * 80000 * w^(d+1) := by
  rw [Agnostic.blocks,mul_assoc]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (thin_count (by omega : 1 ≤ w)) _) (narrow hw)).trans_eq ?_
  rw [mul_pow,pow_succ]; ring

theorem width_power (hw : 2 ≤ w) :
    (2^(36*width w))^8 ≤ (2^72)^8*w := by
  rw [← pow_mul,show 36*width w*8 = 288*width w by ring]
  by_cases h : Nat.log 2 w/288 ≤ 2
  · rw [width,max_eq_left h]
    exact (by rw [← pow_mul] : (2:ℕ)^(288*2) ≤ (2^72)^8).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  · rw [width,max_eq_right (by omega)]
    exact (pow2 (Nat.mul_div_le _ _)).trans ((Nat.pow_log_le_self _ (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))

theorem log_cost (hw : 2 ≤ w) :
    2^(36*width w)*lg w*lg w ≤ 2^80*w := by
  let z := Nat.log 2 w
  have l : lg w ≤ 2^(z/4+2) := by
    have a := (log_compare w).1
    have k := Nat.lt_two_pow_self (n := z/4)
    change lg w ≤ z+1 at a
    rw [pow_add]; omega
  have h : 36*width w+(z/4+2)+(z/4+2) ≤ 80+z := by
    unfold width z; omega
  exact (grow (times (times (le_refl _) l) l) h).trans (by
    rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))

theorem template_log (hw : 2 ≤ w) (hu : u ≤ a*r) (hr : 1 ≤ r) (h : w ≤ a*r) :
    Nat.clog 2 (2*Description.lengthBound (width w) u) ≤ 80*(a+2)*lg r := by
  have le : u ≤ 2^(a+lg r) := hu.trans (times Nat.lt_two_pow_self.le (lg_bound _))
  have e := c2 (times (by decide : 2 ≤ 2^1) (times
    (le_refl (2^(36*width w))) le))
  have f := (log_width hw).2
  have t := scale_log h hr
  unfold Description.lengthBound
  nlinarith [lg_pos hr]

def speed (d : ℕ) := 200*(d+1)
theorem amount (d : ℕ) (hw : 2 ≤ w) :
    Agnostic.amt d w ε ≤ speed d*(lg w + bits (1/ε)) := by
  let l := lg w
  let e := bits (1/ε)
  have one := lg_pos (show 1 ≤ w by omega)
  have a := (log_width hw).2
  have s : Agnostic.scale ε ≤ 2^(4+e) := by
    apply pow2
    apply bits_le.mpr
    rw [pow_add,← mul_one_div]
    have q : 1/ε ≤ (2:ℝ)^e := bits_le.mp le_rfl
    norm_num at q ⊢; exact q
  have c : Agnostic.blocks d w ≤ 2^((9+l)*d+(6+l)) := times
    (power (Agnostic.thin_bound (lg_bound w)) d)
    (Agnostic.shrink_bound (lg_bound w) (by unfold width; omega))
  have g := times (times (by decide : 64 ≤ 2^6) c) (power s 3)
  have z : bits (64*Agnostic.blocks d w*(Agnostic.scale ε)^3) ≤
      6+((9+l)*d+(6+l))+(4+e)*3 := bits_le.mpr (by exact_mod_cast g)
  apply max_le
  · unfold speed; nlinarith [Nat.zero_le (d*e)]
  · refine z.trans ?_; unfold speed l e; nlinarith [Nat.zero_le (d*bits (1/ε))]

theorem budget (d : ℕ) (w : ℕ) (ε : ℝ) :
    Agnostic.blocks d w ≤ 2^Agnostic.amt d w ε ∧
    Agnostic.scale ε ≤ 2^Agnostic.amt d w ε := by
  let b := Agnostic.blocks d w
  let a := Agnostic.scale ε
  have lim : 64*b*a^3 ≤ 2^Agnostic.amt d w ε := by
    have h : 64*(b:ℝ)*(a:ℝ)^3 ≤ 2^Agnostic.amt d w ε := bits_le.mp (le_max_right _ _)
    exact_mod_cast h
  have hp : 1 ≤ b := NeZero.pos b
  have ht : 1 ≤ a := NeZero.pos a
  have hy : 1 ≤ a^3 := one_le_pow₀ ht
  exact ⟨(by nlinarith : b ≤ 64*b*a^3).trans lim,
    (by nlinarith [show a ≤ a^3 by simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 3)]
      : a ≤ 64*b*a^3).trans lim⟩

def coeff (d a : ℕ) :=
  let A := speed d*(a+2)
  (1026^d*80000*a^(d+1) + 2^80*a*(80*(A+2)))*A

theorem agnostic_exponent (d : ℕ) (hw : 2 ≤ w) (hr : 1 ≤ r)
    (lo : r ≤ w) (hi : w ≤ a*r) (ep : bits (1/ε) ≤ r) :
    let u := Agnostic.amt d w ε
    let k := Description.lengthBound (width w) u
    charge (Agnostic.blocks d w) u k * lg r ≤
      coeff d a * r^(d+1) * (lg r + bits (1/ε)) := by
  let u := Agnostic.amt d w ε
  let k := Description.lengthBound (width w) u
  let A := speed d*(a+2)
  let L := lg r+bits (1/ε)
  have hp : a ≤ A := by unfold A speed; nlinarith
  have h : u ≤ A*L := by
    refine (amount d hw).trans ?_
    unfold A L
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith [scale_log hi hr])
  have h' : u ≤ A*r := by
    refine (amount d hw).trans ?_
    unfold A; rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith [lg_le w])
  have ml : lg r ≤ lg w := Nat.clog_mono_right _ (by omega)
  have z := template_log hw h' hr (hi.trans (Nat.mul_le_mul_right _ hp))
  have q : Agnostic.blocks d w*lg r ≤ 1026^d*80000*a^(d+1)*r^(d+1) := by
    rw [mul_assoc _ (a^(d+1)),← mul_pow]
    exact (Nat.mul_le_mul_left _ ml).trans ((blocks_count d hw).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)))
  have x : 2^(36*width w)*lg r*lg r ≤ 2^80*a*r^(d+1) := by
    rw [mul_assoc (2^80)]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ml) ml).trans ((log_cost hw).trans
      (Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_left _ (by
        simpa using Nat.pow_le_pow_right hr (show 1 ≤ d+1 by omega))))))
  have y : 2^(36*width w)*Nat.clog 2 (2*k)*lg r ≤ 2^80*a*(80*(A+2))*r^(d+1) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z)).trans (by
      nlinarith only [Nat.mul_le_mul_right (80*(A+2)) x])
  have out := Nat.mul_le_mul (Nat.add_le_add q y) h
  dsimp only [charge,coeff]
  unfold k u A L at *
  unfold Description.lengthBound at out ⊢
  nlinarith only [out]

end DNF.Cost
