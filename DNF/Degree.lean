import DNF.Weighted
import DNF.Calibration

/-! The degree comparison in the parity section. Taking a discrete
difference and removing its queried bit lowers degree by one. Integer
values are preserved, which gives the denominator bound by induction. -/
noncomputable section
open Finset
namespace DNF.Spectrum
open Restriction Bucket Walsh Local
variable {n a : ℕ} {f : Word n → ℝ}

def DegreeLE (a : ℕ) (f : Word n → ℝ) :=
  ∀ s, a < (support s).card → (cube n).hat f s = 0

def diff (i : Fin n) (f : Word n → ℝ) (x : Word n) :=
  Walsh.bit.χ true (x i) * (f x - f ((Shift.cubeShift n).add x (toggle i (cube n).dc)))

theorem diff_int (i : Fin n) (h : IntegerVal f) : IntegerVal (diff i f) := by
  intro x
  obtain ⟨u,hu⟩ := int_sign (Walsh.bit.sign true) (x i)
  obtain ⟨v,hv⟩ := h x
  obtain ⟨w,hw⟩ := h ((Shift.cubeShift n).add x (toggle i (cube n).dc))
  exact ⟨u*(v-w),by simp [diff,hu,hv,hw]⟩

theorem diff_hat (i : Fin n) (f : Word n → ℝ) (s : Word n) :
    (cube n).hat (diff i f) s = if s i then 0 else 2*(cube n).hat f (toggle i s) := by
  let z := toggle i (cube n).dc
  let S := Shift.cubeShift n
  have e : (cube n).hat (diff i f) s =
      (cube n).hat f (toggle i s) - (cube n).hat (fun x => f (S.add x z)) (toggle i s) := by
    simp only [hat,corr,← Law.sub]
    apply Law.congr
    intro x
    change Walsh.bit.χ true (x i)*(f x-f (S.add x z))*χ s x =
      f x*χ (toggle i s) x - f (S.add x z)*χ (toggle i s) x
    rw [toggle_char]; ring
  have d : (cube n).χ (toggle i s) z = Walsh.bit.χ true (!(s i)) := by
    rw [Walsh.symm]
    change χ (toggle i (cube n).dc) _ = _
    rw [toggle_char,show Bucket.χ (cube n).dc (toggle i s) = 1 from (cube n).one _]
    simp [toggle]
  rw [e,S.hat_add,d]
  cases s i <;> simp [Walsh.bit]
  ring

theorem toggle_card {i : Fin n} {s : Word n} (b : s i = false) :
    (support (toggle i s)).card = (support s).card+1 := by
  have h : support (toggle i s) = insert i (support s) := by
    ext j
    by_cases e : j = i <;> simp [support,toggle,e,b]
  rw [h,card_insert_of_not_mem (by simp [support,b])]

theorem diff_degree (i : Fin n) (h : DegreeLE (a+1) f) : DegreeLE a (diff i f) := by
  intro s hs
  rw [diff_hat]
  cases e : s i
  · simp [h _ (by rw [toggle_card e]; omega : a+1 < (support (toggle i s)).card)]
  · rfl

private theorem nonzero_index {s : Word n} (h : s ≠ (cube n).dc) : ∃ i, s i = true := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨i,Bool.eq_true_of_not_eq_false hi⟩

private theorem dc_grid (a : ℕ) (h : IntegerVal f)
    (hs : ∀ s, s ≠ (cube n).dc → ∃ j : ℤ, (cube n).hat f s * ((2^a : ℕ):ℝ) = j) :
    Grid (2^a) ((cube n).hat f) := by
  let W := cube n
  intro s
  by_cases he : s = W.dc
  · subst s
    let A := univ.erase W.dc
    have e : ∑ i, W.hat f i = f W.dc := by
      simpa only [W.symm _ W.dc,W.one,mul_one] using W.inverse f W.dc
    rw [← add_sum_erase _ _ (mem_univ W.dc)] at e
    have H : ∀ i : A, ∃ j : ℤ, W.hat f i * ((2^a : ℕ):ℝ) = j :=
      fun i => hs i (mem_erase.mp i.property).1
    choose j hj using H
    obtain ⟨z,hz⟩ := h W.dc
    refine ⟨z*(2^a : ℕ) - ∑ i, j i,?_⟩
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sum,← hz,← e,add_mul]
    have eq : (∑ i ∈ A, W.hat f i) * ((2^a : ℕ):ℝ) = ∑ i, (j i:ℝ) := by
      rw [sum_mul,sum_subtype A (fun _ => Iff.rfl)]
      exact sum_congr rfl fun i _ => hj i
    rw [eq,add_sub_cancel_right]
  · exact hs s he

theorem dyadic (h : IntegerVal f) (hd : DegreeLE a f) : Grid (2^a) ((cube n).hat f) := by
  induction a generalizing f with
  | zero =>
    apply dc_grid 0 h
    intro s hs
    obtain ⟨i,hi⟩ := nonzero_index hs
    have p : 0 < (support s).card := card_pos.mpr ⟨i,by simp [support,hi]⟩
    exact ⟨0,by simp [hd s p]⟩
  | succ a ih =>
    apply dc_grid _ h
    intro s hs
    obtain ⟨i,hi⟩ := nonzero_index hs
    obtain ⟨j,hj⟩ := ih (diff_int i h) (diff_degree i hd) (toggle i s)
    have b : toggle i s i = false := by simp [toggle,hi]
    rw [diff_hat,b,if_neg (by decide : ¬false = true),toggle_twice i s] at hj
    exact ⟨j,by rw [← hj,pow_succ,Nat.cast_mul,Nat.cast_ofNat]; ring⟩

theorem degree_bounds (h : IntegerVal f) (hf : Bounded f) (hd : DegreeLE a f) :
    (cube n).mass f ≤ (2:ℝ)^a ∧ norm f ≤ 8^a := by
  let W := cube n
  have le (s) : |W.hat f s| ≤ (2:ℝ)^a * W.hat f s ^ 2 := by
    obtain ⟨j,hj⟩ := dyadic h hd s
    push_cast at hj
    by_cases e : j = 0
    · rw [e,Int.cast_zero] at hj
      have eq := (mul_eq_zero.mp hj).resolve_right (by positivity)
      simp [W,eq]
    have t : (1:ℝ) ≤ |(j:ℝ)| := by
      have pos : (0:ℤ) < |j| := abs_pos.mpr e
      exact_mod_cast (show (1:ℤ) ≤ |j| by omega)
    rw [← hj,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^a)] at t
    rw [← sq_abs]
    exact (le_mul_of_one_le_right (abs_nonneg _) t).trans_eq (by unfold W; ring)
  have m : W.mass f ≤ 2^a := by
    refine (sum_le_sum (fun i _ => le i)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) (W.energy_le hf)
  refine ⟨m,le_trans ?_ ((mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ 4^a)).trans_eq
    (by rw [← mul_pow]; norm_num))⟩
  rw [mass,mul_sum]
  apply sum_le_sum
  intro s _
  by_cases u : (support s).card ≤ a
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) u) (abs_nonneg _)
  · simp [W,hd s (lt_of_not_ge u)]

end DNF.Spectrum
