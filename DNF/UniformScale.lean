import DNF.UniformLearners
import DNF.ThresholdScale

/-! Absorb ordinary binary parameter lengths into the stated paper
allowances. The final comparison uses the smaller of the two costs in
the realizable case, so computing the comparison needs no extra term. -/
noncomputable section
namespace DNF.Uniform
open Cost Params Circuit Switch
variable {s d D m w n E u : ℕ} {ε δ W : ℝ}

structure Covers (s d D : ℕ) (W ε : ℝ) (E : ℕ) : Prop where
  size : lg s ≤ 2^(240*E)
  depth : d ≤ 2^(240*E)
  cutoff : lg D ≤ 2^(240*E)
  weight : bits W + 1 ≤ 2^(240*E)
  error : bits (1/ε) + 1 ≤ 2^(240*E)

theorem bits_one : bits 1 = 0 := Nat.eq_zero_of_le_zero (bits_le.mpr (by simp))
theorem Covers.agnostic (hw : 2 ≤ w) (a : lg s ≤ w) (b : d ≤ w) (c : bits (1/ε) ≤ w) :
    Covers s d 0 1 ε (agnE d w ε) := by
  have h : 64*width w ≤ Agnostic.amt d w ε := le_max_left _ _
  have z : Agnostic.amt d w ε ≤ agnE d w ε :=
    (Nat.le_mul_of_pos_left _ (NeZero.pos (Agnostic.blocks d w))).trans (Nat.le_add_right _ _)
  have t := (log_width hw).1
  have k : w+1 ≤ 2^(240*agnE d w ε) := grow (top _) (show lg w ≤ _ by omega)
  have := lg_le 0
  exact ⟨by omega,by omega,by omega,by rw [bits_one]; omega,by omega⟩

theorem Covers.dnf (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) :
    Covers s 0 0 1 ε (agnE 0 (Agnostic.U s ε+2) ε) := by
  obtain ⟨_,g,h⟩ := size_bits hs he hu
  have a : lg s ≤ L s := Nat.clog_mono_right _ (by omega)
  exact Covers.agnostic (by omega) (by omega) (by omega) (by omega)

theorem Covers.ac (d : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) :
    Covers s d 0 1 ε (agnE d (Agnostic.wide d (Agnostic.U s ε)) ε) := by
  obtain ⟨_,g,h⟩ := size_bits hs he hu
  have a : lg s ≤ L s := Nat.clog_mono_right _ (by omega)
  have l := Agnostic.wide_room d (Agnostic.U s ε)
  have k : d ≤ Agnostic.wide d (Agnostic.U s ε) := by
    unfold Agnostic.wide
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  exact Covers.agnostic (by omega) (by omega) k (by omega)

theorem charge_ge (b u k : ℕ) [NeZero b] : u ≤ charge b u k :=
  (Nat.le_mul_of_pos_left _ (NeZero.pos b)).trans (Nat.le_add_right _ _)

theorem marginInputs {A : ℝ} (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1)
    (a : W ≤ A) (l : A/ε ≤ (2:ℝ)^u) :
    A ≤ (2:ℝ)^u ∧ bits W ≤ u ∧ bits (1/ε) ≤ u := by
  have g := ((le_div_iff₀ he).mpr
    (mul_le_of_le_one_right (show 0 ≤ A by linarith) hu)).trans l
  exact ⟨g,bits_le.mpr (a.trans g),
    bits_le.mpr ((div_le_div_of_nonneg_right (hw.trans a) he.le).trans l)⟩

theorem sizes (s d : ℕ) : s+1 ≤ positions s (d+2) ∧ d ≤ positions s (d+2) := by
  have e := Circuit.enough s (d+2)
  refine ⟨by omega,?_⟩
  unfold positions
  exact (show d ≤ 8*(d+2+1) by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem Covers.localBound (h : m = positions s (d+2)) (hw : 1 ≤ W)
    (he : 0 < ε) (hu : ε ≤ 1) (g : Threshold.amt m d D W ε ≤ E) :
    Covers s d D W ε E := by
  let b := Threshold.blocks m d D
  have bp : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have a := Threshold.weight hw m d
  have f : 1 ≤ factor m := by simp [factor]
  have p : (m:ℝ) ≤ Threshold.M m d W := by
    have k := pow_le_pow_right₀ f (show 1 ≤ d+1 by omega)
    rw [pow_one] at k
    refine le_trans (b := factor m) (by unfold factor; linarith [Nat.cast_nonneg (α := ℝ) m])
      (k.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have r : Threshold.M m d W ≤ 256*b*Threshold.M m d W :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  obtain ⟨z,bw,be⟩ := marginInputs hw he hu (a.trans r)
    (bits_le.mp ((le_max_right _ _).trans g))
  have t : m ≤ 2^E := by exact_mod_cast (p.trans r).trans z
  have y := sizes s d
  have k := lg_le s
  have l := lg_le D
  have v : 64*D ≤ E := (le_max_left _ _).trans g
  have j : 2^E ≤ 2^(240*E) := pow2 (by omega)
  have := Nat.lt_two_pow_self (n := E)
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem Covers.fast (h : m = positions s (d+2)) (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) :
    Covers s d 0 W ε (fastE m d W ε) := by
  let b := Threshold.beta m (d+1)
  let u := Threshold.precision b d W ε
  have bp : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have kg := Threshold.K_ge d
  have z : W ≤ 128*b*Threshold.K d*W :=
    le_mul_of_one_le_left (by linarith) (by nlinarith)
  obtain ⟨t,bw,be⟩ := marginInputs (u := u) hw he hu z (bits_le.mp le_rfl)
  have w : b ≤ 2^u := by
    have v : (b:ℝ) ≤ 128*b*Threshold.K d*W :=
      (by nlinarith : (b:ℝ) ≤ 128*b*Threshold.K d).trans
        (le_mul_of_one_le_right (by positivity) hw)
    exact_mod_cast v.trans t
  have k : lg s ≤ residualDepth m := Nat.clog_mono_right 2 (by
    have := sizes s d; omega)
  have l : residualDepth m ≤ b :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 512)).trans ((thin_lower _).trans
      ((Nat.le_self_pow (Nat.succ_ne_zero d) _).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))))
  have r : 2^d ≤ b := by
    have p : 2 ≤ thin (residualDepth m) := by
      have := wide_enough s (d+2)
      have := thin_lower (residualDepth m)
      rw [h] at *; omega
    exact (pow2 (Nat.le_succ _)).trans ((Nat.pow_le_pow_left p _).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos _)))
  have j := Nat.lt_two_pow_self (n := d)
  have i := Nat.lt_two_pow_self (n := u)
  have v : 2^u ≤ 2^(240*fastE m d W ε) :=
    pow2 ((Nat.le_mul_of_pos_left u (NeZero.pos b)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  have := lg_le 0
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem Covers.main (s d : ℕ) (he : 0 < ε) (hu : ε ≤ 1) :
    Covers s d 0 1 ε (mainE s d ε) := by
  let m := positions s (d+2)
  let D := width (residualDepth m)
  have hw : 1 ≤ (2*s+3:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have a := Covers.localBound (m := m) rfl hw he hu (D := D)
    (E := tradeE m d D (2*s+3) ε) (charge_ge ..)
  have b := Covers.fast (m := m) rfl hw he hu
  have aux {e j} (h : Covers s d j (2*s+3) ε e) : Covers s d 0 1 ε e :=
    ⟨h.size,h.depth,(lg_le 0).trans (Nat.zero_le _),by rw [bits_one]; exact Nat.two_pow_pos _,h.error⟩
  rw [mainE,min_def]; split
  · exact aux a
  exact aux b
end DNF.Uniform
