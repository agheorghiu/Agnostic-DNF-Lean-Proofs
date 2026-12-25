import DNF.LearnerBounds

/-! The two exponents for depth `d+3`. `minimum` states the bound with
the logarithm cleared. The eighth-root factor `z` satisfies an integer
eighth-power bound, so no rounding of fractional powers is needed. -/
noncomputable section
namespace DNF.Cost
open Params Circuit Switch Threshold Realizable
variable {s n d m w r l : ℕ} {ε δ : ℝ}

def A (d : ℕ) := d+12
def T (d : ℕ) := 512*(d+12)^2
def B (d : ℕ) := 1026 * 1026^d * 80000 * (A d)^(d+1)
def G (d : ℕ) := 1026 * (1026*A d)^(d+1)

theorem residual (hs : 1 ≤ s) (d : ℕ) :
    let w := residualDepth (positions s (d+2))
    L s ≤ w ∧ w ≤ A d * L s := by
  have h : 1 ≤ L s := Nat.clog_pos (by decide) (by omega)
  have x : 2*s ≤ 2^L s := top _
  have y := times (by decide : 2 ≤ 2^1) (times (times (by decide : 8 ≤ 2^3)
    (Nat.lt_two_pow_self (n := d+2+1)).le) (power (by omega : s+1 ≤ 2^L s) 2))
  exact ⟨Nat.clog_mono_right _ (by have := enough s (d+2); omega),
    (c2 y).trans (by unfold A; nlinarith)⟩

theorem blocks_main (hw : 2 ≤ residualDepth m) (hl : l ≤ residualDepth m)
    (ha : residualDepth m ≤ A d*l) :
    blocks m d (width (residualDepth m))*lg l ≤ B d*l^(d+1) ∧
    beta m (d+1) ≤ G d*l^(d+1) := by
  have b := blocks_count d hw
  have le : lg l ≤ lg (residualDepth m) := Nat.clog_mono_right _ (by omega)
  have q := thin_count (by decide : 1 ≤ 1)
  have x := thin_count (by omega : 1 ≤ residualDepth m)
  constructor
  · rw [blocks,beta,mul_assoc,mul_assoc]
    have e := (Nat.mul_le_mul_left (thin (residualDepth m)^d)
      (Nat.mul_le_mul_left (shrink (residualDepth m) (width (residualDepth m))) le)).trans
        (by rw [← mul_assoc]; exact b : _ ≤ 1026^d * 80000 * residualDepth m^(d+1))
    refine (Nat.mul_le_mul q e).trans ?_
    have t := Nat.pow_le_pow_left ha (d+1)
    rw [mul_pow] at t
    unfold B
    nlinarith only [Nat.mul_le_mul_left (1026*(1026^d*80000)) t]
  · rw [G,mul_assoc,← mul_pow]
    exact Nat.mul_le_mul q (Nat.pow_le_pow_left (x.trans (by rw [mul_assoc]; gcongr)) _)

theorem rel_scale (hs : 1 ≤ s) (he : 0 < ε) :
    (2*s+3:ℝ)/ε ≤ 2^(2+Agnostic.U s ε) := by
  have h : 2*s/ε ≤ (2:ℝ)^Agnostic.U s ε := bits_le.mp le_rfl
  rw [pow_add,div_le_iff₀ he]
  linarith [(div_le_iff₀ he).mp h,show (1:ℝ) ≤ s by exact_mod_cast hs]

theorem precision_for {D : ℕ} (hs : 1 ≤ s) (he : 0 < ε) (hr : 1 ≤ Agnostic.U s ε)
    (hw : residualDepth m ≤ A d*Agnostic.U s ε) (hd : 1 ≤ D) (dw : D ≤ 2+residualDepth m) :
    amt m d D (2*s+3) ε ≤ T d*Agnostic.U s ε ∧
    precision (beta m (d+1)) d (2*s+3) ε ≤ T d*Agnostic.U s ε := by
  let w := residualDepth m
  let r := Agnostic.U s ε
  have h : w ≤ (d+12)*r := hw
  have h₁ := Nat.mul_le_mul_left d h
  have h₂ := Nat.mul_le_mul_left d hr
  have k : 1 ≤ r := hr
  have p := Agnostic.thin_bound (by decide : 1 ≤ 2^0)
  have q := Agnostic.thin_bound (Nat.lt_two_pow_self (n := w)).le
  have f := Agnostic.shrink_bound (Nat.lt_two_pow_self (n := w)).le hd
  have t := times (times p (power q d)) f
  have t' := times p (power q (d+1))
  have u : (blocks m d D:ℝ) ≤ 2^(9+0+(9+w)*d+(6+w)) := by exact_mod_cast t
  have u' : (beta m (d+1):ℝ) ≤ 2^(9+0+(9+w)*(d+1)) := by exact_mod_cast t'
  have fac : factor m ≤ 2^(w+3) := by
    have e : 2*m ≤ 2^w := top _
    have z : (2:ℝ)*m ≤ 2^w := by exact_mod_cast e
    rw [pow_add,factor]; linarith [one_le_pow₀ (n := w) (by norm_num : (1:ℝ) ≤ 2)]
  have weight := rel_scale hs he
  change (2*s+3:ℝ)/ε ≤ 2^(2+r) at weight
  change D ≤ 2+w at dw
  change amt m d D (2*s+3) ε ≤ T d*r ∧ _
  constructor
  · apply max_le
    · unfold T; nlinarith [Nat.zero_le (d*d*r)]
    · have rate := mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 512))
        (mul_le_mul weight (pow_le_pow_left₀ (by unfold factor; positivity) fac (d+1))
          (by unfold factor; positivity) (by positivity)) (by unfold factor; positivity) (by positivity)
      apply bits_le.mpr
      refine le_trans (le_of_eq ?_) (rate.trans ?_)
      · unfold M; ring
      rw [show (512:ℝ) = 2^9 by norm_num,← pow_mul,← pow_add,← pow_add,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      unfold T; nlinarith [Nat.zero_le (d*d*r)]
  · apply bits_le.mpr
    have e := mul_le_mul (mul_le_mul_of_nonneg_left u' (by norm_num : (0:ℝ) ≤ 128*60))
      (mul_le_mul_of_nonneg_left weight (by positivity : (0:ℝ) ≤ 2^(d+1)))
      (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) (e.trans ?_)
    · unfold K; ring
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (128:ℝ)*60 ≤ 2^13) (by positivity)) (by positivity)).trans ?_
    rw [← pow_add,← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    change _ ≤ T d*r
    unfold T; nlinarith [Nat.zero_le (d*d*r)]

theorem precision_main (hs : 1 ≤ s) (he : 0 < ε) (hr : 1 ≤ Agnostic.U s ε)
    (hw : residualDepth m ≤ A d*Agnostic.U s ε) :
    amt m d (width (residualDepth m)) (2*s+3) ε ≤ T d*Agnostic.U s ε ∧
    precision (beta m (d+1)) d (2*s+3) ε ≤ T d*Agnostic.U s ε :=
  precision_for hs he hr hw (by unfold width; omega)
    (by unfold width; have := Nat.log_le_self 2 (residualDepth m); omega)

def mainQ (n s d : ℕ) (ε δ : ℝ) :=
  let m := positions s (d+2)
  let c := costs s d ε
  if c.1 ≤ c.2 then tradeQ n m d (width (residualDepth m)) (2*s+3) ε δ
  else fastQ n (beta m (d+1)) d (2*s+3) ε δ

theorem main_queries (n d : ℕ) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) (s : ℕ) :
    let c := costs s d ε
    mainQ n s d ε δ ≤ 2^(240*min c.1 c.2+16*dim n+conf δ) := by
  let m := positions s (d+2)
  have hw : (1:ℝ) ≤ 2*s+3 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  unfold mainQ
  dsimp only
  split
  · rename_i h
    rw [min_eq_left h]
    exact grow (trade n m d (width_range (wide_enough s (d+2))).1 hw he hu hd).1
      (by dsimp only [costs,m]; omega)
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    exact (threshold n d (NeZero.pos (beta m (d+1))) hw he hu hd).1

theorem minimum (d : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) :
    let c := costs s d ε
    let E := min c.1 c.2
    let r := Agnostic.U s ε
    let l := L s
    E ≤ G d*l^(d+1)*(T d*r) ∧
    ∃ z : ℕ, z^8 ≤ (2^72)^8 * A d*l ∧
      E*lg l ≤ B d*l^(d+1)*(T d*r) + z*(T d*r)*(80*(T d+2)*lg r)*lg l := by
  let m := positions s (d+2)
  let w := residualDepth m
  let r := Agnostic.U s ε
  let l := L s
  obtain ⟨hl,e,_⟩ := size_bits hs he hu
  have hr := hl.trans e
  obtain ⟨lo,hi⟩ := residual hs d
  have hw := wide_enough s (d+2)
  have t : w ≤ A d*r := hi.trans (Nat.mul_le_mul_left _ e)
  have p : A d ≤ T d := by unfold T A; nlinarith only [Nat.zero_le d,Nat.zero_le (d*d)]
  have q : w ≤ T d*r := t.trans (Nat.mul_le_mul_right _ p)
  obtain ⟨a,b⟩ := blocks_main hw lo hi
  obtain ⟨h,g⟩ := precision_main hs he hr t
  have logk := template_log hw h hr q
  refine ⟨(min_le_right _ _).trans (Nat.mul_le_mul b g),2^(36*width w),
    (width_power hw).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hi),?_⟩
  refine (Nat.mul_le_mul_right _ (min_le_left _ _)).trans ?_
  dsimp only [costs,Description.lengthBound]
  rw [add_mul,mul_right_comm (blocks _ _ _)]
  exact Nat.add_le_add (Nat.mul_le_mul a h)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) logk))

end DNF.Cost
