import DNF.ProgramBounds

/-! The same exponent controls the scheduled scans, including the ones
for generating the tests, and the executable learner's fair-bit input. -/
namespace DNF.Run.Program
open Cost Traversal
variable {n b m d D s w u k : ℕ} {W ε δ : ℚ}

theorem agnostic_bound (n d : ℕ) (hw : 2 ≤ w) (he : 0 < (ε:ℝ)) (hd : 0 < (δ:ℝ)) :
    Budget n (Arithmetic.bound n (agnE d w ε) δ) (agnostic d w ε δ) := by
  let u := Agnostic.amt d w ε
  let k := Description.lengthBound (Params.width w) u
  let b := Agnostic.blocks d w
  obtain ⟨p,q⟩ := Cost.budget d w ε
  have hD := (Params.width_range hw).1
  have h : 64*Params.width w ≤ u := le_max_left _ _
  obtain ⟨hk,hl⟩ := Reduction.lengths hD h
  have a := local_room n δ (by omega : 1 ≤ k) hl (by omega) p
  simp only [agnostic,Schedule.accuracy_eq,Schedule.blocks_eq,Schedule.scale_eq,
    Schedule.validate_eq,Schedule.repeats_eq,Rat.cast_div,Rat.cast_ofNat]
  refine several_bound (e := .tests k (3*u+1)) a ?_ ?_
  · rw [Oracle.dyadic]
    have hu : u ≤ agnE d w ε :=
      (Nat.le_mul_of_pos_left _ (NeZero.pos _)).trans (Nat.le_add_right _ _)
    have : 1 ≤ dim n := Nat.succ_pos _
    exact grow (times (by decide : 2 ≤ 2^1) (times q le_rfl)) (by omega)
  · rw [Engine.plan,Schedule.local_length]
    exact (Cost.agnostic n d hw he hd).1

private theorem local_margin [NeZero b] (n : ℕ) (hk : 1 ≤ k) (hl : k+1 ≤ 2^(3*u+1))
    (hu : 1 ≤ u) (hb : b ≤ 2^u) (he : 0 < (ε:ℝ)) (hd : 0 < (δ:ℝ))
    (ha : 1/(ε:ℝ) ≤ 2^u) :
    Budget n (Arithmetic.bound n (charge b u k) δ)
      (margin (.tests k (3*u+1)) b (Reduction.padding u) ε δ) := by
  rw [margin,Schedule.trials_eq,Schedule.validate_eq]
  apply one_bound (e := .tests k (3*u+1)) (local_room n δ hk hl hu hb)
  rw [Engine.plan,Schedule.local_length]
  exact grow (margin_batch he hd (NeZero.pos b) hu ha (grid_for n hk hl hu hb))
    (by unfold charge; omega)

theorem trade_bound (n m d : ℕ) (hD : 2 ≤ D) (hw : 1 ≤ (W:ℝ))
    (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    Budget n (Arithmetic.bound n (tradeE m d D W ε) δ) (trade m d D W ε δ) := by
  let b := Threshold.blocks m d D
  let u := Threshold.amt m d D W ε
  have h : (b:ℝ)*(256*Threshold.M m d W)/ε ≤ 2^u := by
    rw [← mul_assoc,mul_comm (b:ℝ)]; exact Params.bits_le.mp (le_max_right _ _)
  obtain ⟨p,q,z⟩ := margin_room hw he hu (NeZero.pos b) _ (by linarith [Threshold.weight hw m d]) h
  obtain ⟨hk,hl⟩ := Reduction.lengths hD (show 64*D ≤ u from le_max_left _ _)
  simp only [trade,Schedule.level_eq,Schedule.count_eq]
  exact local_margin n (by omega : 1 ≤ Description.lengthBound D u) hl z p he hd q

theorem sparse_bound (n m d : ℕ) (hD : 2 ≤ D) (hw : 1 ≤ (W:ℝ))
    (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    let u := Sparse.accuracy m d D W ε
    Budget n (Arithmetic.bound n (charge (Threshold.blocks m d D) u (Sparse.limit D u)) δ)
      (sparse m d D W ε δ) := by
  let b := Threshold.blocks m d D
  let u := Sparse.accuracy m d D W ε
  have ht : Threshold.amt m d D W ε ≤ u := le_max_right _ _
  have h : (b:ℝ)*(256*Threshold.M m d W)/ε ≤ 2^u := by
    rw [← mul_assoc,mul_comm (b:ℝ)]; exact Params.bits_le.mp ((le_max_right _ _).trans ht)
  obtain ⟨p,q,z⟩ := margin_room hw he hu (NeZero.pos b) _ (by linarith [Threshold.weight hw m d]) h
  obtain ⟨hk,hl⟩ := Sparse.lengths (by omega : 1 ≤ D) (show 1024*D^2 ≤ u from le_max_left _ _)
  simp only [sparse,Schedule.level_eq,Schedule.count_eq]
  exact local_margin n hk hl z p he hd q

theorem threshold_bound (n m d : ℕ) (hw : 1 ≤ (W:ℝ))
    (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    let b := Threshold.beta m (d+1)
    Budget n (Arithmetic.bound n (b*Threshold.precision b d W ε) δ) (threshold m d W ε δ) := by
  let b := Threshold.beta m (d+1)
  let u := Threshold.precision b d W ε
  have h : (b:ℝ)*(128*Threshold.K d*W)/ε ≤ 2^u := by
    rw [← mul_assoc,← mul_assoc,mul_comm (b:ℝ)]; exact Params.bits_le.mp le_rfl
  obtain ⟨p,q,z⟩ := margin_room hw he hu (NeZero.pos b) _ (by nlinarith [Threshold.K_ge d]) h
  simp only [threshold,margin,Schedule.trials_eq,Schedule.validate_eq,Schedule.beta_eq,
    Schedule.precision_eq]
  apply one_bound (e := .parities u u) (parity_room n δ z p)
  rw [Engine.plan,Schedule.parity_length]
  exact (Cost.threshold n d (NeZero.pos b) hw he hu hd).1

theorem realizable_bound (n s d : ℕ) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    let c := Realizable.costs s d ε
    Budget n (Arithmetic.bound n (min c.1 c.2) δ) (realizable s d ε δ) := by
  have hw : 1 ≤ ((2*s+3:ℚ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]
  simp only [realizable,Schedule.costs_eq]
  split
  · rename_i h
    rw [min_eq_left h]
    have t := trade_bound n (Circuit.positions s (d+2)) d
      (Params.width_range (wide_enough s (d+2))).1 hw he hu hd
    push_cast at t
    exact t
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    have t := threshold_bound n (Circuit.positions s (d+2)) d hw he hu hd
    push_cast at t
    exact t

open Restriction in
theorem proper_bound (n r : ℕ) (signed : Bool) (he : 0 < (ε:ℝ)) (hd : 0 < (δ:ℝ)) :
    Budget n (Parity.base n r ε δ) (.short signed r ε δ) := by
  let R := Parity.base n r ε δ
  let J := Threshold.trials δ
  let I := Parity.Locations n r ε
  have h := Parity.budget n r he hd
  letI : Fact (4 ≤ R) := ⟨h.base⟩
  have j : J ≤ R := grow (validation_trials
    (by norm_num : (0:ℝ)<3/4) (by norm_num : 1/(3/4:ℝ) ≤ 2^1) hd) (by omega)
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have q : Parity.batchSize n r ε δ ≤ R := grow (Parity.query_bound n r he hd) (by omega)
  have a : Fintype.card I ≤ R :=
    (Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos (Parity.repeats ε)) 2)).trans
      ((Nat.le_mul_of_pos_left _ (NeZero.pos J)).trans ((Nat.le_add_right _ _).trans q))
  constructor
  · simp only [execute,Run.proper,plan_eq,Schedule.searches_eq,Schedule.trials_eq,
      Schedule.validate_eq,Schedule.up_eq,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    have ab := h.base
    have t : Fintype.card I*(2*n) ≤ RandomBits.seedBudget n R := by
      refine le_trans ?_ (RandomBits.grid_le n (by omega : 1 ≤ R))
      refine (Nat.mul_le_mul a (Nat.mul_le_mul_right n (by omega : 2 ≤ R))).trans ?_
      rw [mul_comm R n]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
    exact seed_bits (grow (tapes_le n r (Bucket.repetitions (ε/4) (1/8)) (ε/4)) t) j h.checks
  · have u := h.slots
    have v := h.choices
    have w := h.edges
    simp only [Parity.Choices,Parity.Edge,Parity.Slot,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_option,Fintype.card_bool,Word,Fintype.card_fun] at u v w
    have z := (short_bound h.dimension h.address j a q u v w).widen (by decide : 48 ≤ 49)
    dsimp only [I,Parity.Locations] at z
    rw [Bucket.queries] at z
    simp only [visits,Schedule.rank_eq,Schedule.searches_eq,Schedule.trials_eq,Schedule.up_eq,
      Schedule.validate_eq,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact z
  · exact h.dimension

end DNF.Run.Program
