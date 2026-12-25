import DNF.Fourier
import Mathlib.Data.Real.Archimedean

/-! Appendix B. Every term gets its own block of `w` bits. No assignment to
one of these blocks affects any other term. Padding variables are ignored. -/
noncomputable section
open Finset
namespace DNF.Tribes

abbrev Bits (w : ℕ) := Fin w → Bool
abbrev GroupBits (m w : ℕ) := Fin m → Bits w
abbrev Input (t m w r : ℕ) := (Fin t → GroupBits m w) × Bits r

def basis (t m w r : ℕ) : Walsh (Input t m w r) :=
  (((Walsh.cube w).power (Fin m)).power (Fin t)).pair (Walsh.cube r)

def miss {w : ℕ} (x : Bits w) : ℝ := if x = (fun _ => true) then 0 else 1
def noneHit {m w : ℕ} (x : GroupBits m w) := ∏ i, miss (x i)
def factor {m w : ℕ} (x : GroupBits m w) := 2 * noneHit x - 1
def comparator {t m w r : ℕ} (x : Input t m w r) := 1 - 2 * ∏ j, noneHit (x.1 j)
def labels {t m w r : ℕ} (x : Input t m w r) := -(∏ j, factor (x.1 j))
def p (w : ℕ) : ℝ := 1 / 2 ^ w
def q (w m : ℕ) : ℝ := (1 - p w) ^ m

variable {t m w r : ℕ}

theorem dimension (t m w r : ℕ) :
    Fintype.card (Input t m w r) = 2 ^ (t*m*w+r) := by
  simp only [Input, Bits, GroupBits, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, pow_add, ← pow_mul]
  ring_nf

theorem noneHit_zero (x : GroupBits m w) :
    noneHit x = 0 ↔ ∃ i, ∀ j, x i j = true := by
  simp [noneHit, prod_eq_zero_iff, miss, funext_iff]

theorem binary (x : GroupBits m w) : noneHit x = 0 ∨ noneHit x = 1 := by
  by_cases h : ∃ i, ∀ j, x i j = true
  · exact Or.inl ((noneHit_zero x).mpr h)
  right
  apply prod_eq_one
  intro i _
  exact if_neg (fun he => h ⟨i, fun j => congrFun he j⟩)

theorem accepts (x : Input t m w r) :
    comparator x = 1 ↔ ∃ j i, ∀ k, x.1 j i k = true := by
  simp [comparator, prod_eq_zero_iff, noneHit_zero]

theorem comparator_sign : Sign (comparator : Input t m w r → ℝ) := by
  intro x
  by_cases h : ∃ j i, ∀ k, x.1 j i k = true
  · exact Or.inl ((accepts x).mpr h)
  have hu : ∏ j, noneHit (x.1 j) = 1 :=
    prod_eq_one fun j _ => (binary _).resolve_left fun hh => h ⟨j, (noneHit_zero _).mp hh⟩
  right
  norm_num [comparator, hu]

theorem labels_sign : Sign (labels : Input t m w r → ℝ) := by
  intro x
  have h : |labels x| = 1 := by
    rw [labels, abs_neg, abs_prod]
    apply prod_eq_one
    intro i _
    rcases binary (x.1 i) with h|h <;> norm_num [factor, h]
  rcases le_total 0 (labels x) with k|k
  · exact .inl ((abs_of_nonneg k).symm.trans h)
  · rw [abs_of_nonpos k] at h
    exact .inr (by linarith)

theorem miss_mean : (uniform (Bits w)).avg miss = 1 - p w := by
  have e (x : Bits w) : miss x = 1 - (if x = (fun _ => true) then 1 else 0 : ℝ) := by
    unfold miss
    split <;> norm_num
  simp_rw [show (miss : Bits w → ℝ) = _ from funext e, Law.sub, Law.const]
  simp [uniform, p, Bits, Fintype.card_fun]

theorem noneHit_mean : (uniform (GroupBits m w)).avg noneHit = q w m := by
  unfold noneHit
  rw [uniform_pi (fun (_ : Fin m) => (miss : Bits w → ℝ))]
  simp [miss_mean, q]

theorem factor_mean : (uniform (GroupBits m w)).avg factor = 2 * q w m - 1 := by
  unfold factor
  rw [Law.sub, Law.scale, Law.const, noneHit_mean]

theorem miss_hat (s : Bits w) (hs : s ≠ (Walsh.cube w).dc) :
    |(Walsh.cube w).hat miss s| = p w := by
  let W := Walsh.cube w
  have h (x : Bits w) : miss x * W.χ s x =
      1 * W.χ s x - (if x = (fun _ => true) then W.χ s x else 0) := by
    unfold miss
    split <;> ring
  have hz := W.hat_one s
  rw [if_neg (Ne.symm hs)] at hz
  unfold Walsh.hat corr at hz ⊢
  change |(uniform (Bits w)).avg (fun x => miss x * W.χ s x)| = _
  simp_rw [h, Law.sub, hz, zero_sub, abs_neg]
  simp [uniform, abs_div, W.unit, Bits, Fintype.card_fun, p]

theorem miss_hat_le (s : Bits w) : |(Walsh.cube w).hat miss s| ≤ 1 := by
  refine ((Walsh.cube w).hat_bound _ _).trans ((uniform _).le fun x => ?_)
  dsimp [miss]
  split <;> norm_num

theorem noneHit_hat (s : GroupBits m w)
    (hs : s ≠ ((Walsh.cube w).power (Fin m)).dc) :
    |((Walsh.cube w).power (Fin m)).hat noneHit s| ≤ p w := by
  let W := Walsh.cube w
  have e : (W.power (Fin m)).hat noneHit s = ∏ i, W.hat miss (s i) :=
    Walsh.coeff_tensor (fun _ => miss) (fun i => W.χ (s i))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  rw [e, abs_prod, ← mul_prod_erase _ _ (mem_univ i)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one
    (fun _ _ => abs_nonneg _) (fun j _ => miss_hat_le (s j)))).trans ?_
  exact (miss_hat _ hi).le

theorem factor_hat (hbal : |2 * q w m - 1| ≤ 2 * p w) (s : GroupBits m w) :
    |((Walsh.cube w).power (Fin m)).hat factor s| ≤ 2 * p w := by
  let W := (Walsh.cube w).power (Fin m)
  by_cases hs : s = W.dc
  · rw [hs, W.hat_dc, factor_mean]
    exact hbal
  have e : W.hat factor s = 2 * W.hat noneHit s - W.hat (fun _ => 1) s := by
    simp only [Walsh.hat, corr, factor, sub_mul, mul_assoc, Law.sub, Law.scale]
  rw [e, W.hat_one, if_neg (Ne.symm hs), sub_zero, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (noneHit_hat _ hs) (by norm_num)

theorem labels_hat (hbal : |2 * q w m - 1| ≤ 2 * p w) (s : Input t m w r) :
    |(basis t m w r).hat labels s| ≤ (2 * p w)^t := by
  let V := (Walsh.cube w).power (Fin m)
  let W := V.power (Fin t)
  have h := (Walsh.cube r).hat_bound
    (fun z => W.hat (fun x => labels (x,z)) s.1) s.2
  rw [W.hat_pair] at h
  refine h.trans ((uniform _).le fun z => ?_)
  change |corr (fun x => -(∏ i, factor (x i))) (W.χ s.1)| ≤ _
  have e : corr (fun x => -(∏ i, factor (x i))) (W.χ s.1) =
        -(∏ i, V.hat factor (s.1 i)) := by
    simp only [corr, neg_mul, Law.neg]
    exact congrArg Neg.neg (Walsh.coeff_tensor (fun _ => factor) (fun i => V.χ (s.1 i)))
  rw [e, abs_neg, abs_prod]
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    prod_le_prod (s := univ) (f := fun i => |V.hat factor (s.1 i)|)
      (g := fun _ => 2 * p w) (fun _ _ => abs_nonneg _) (fun i _ => factor_hat hbal _)

theorem labels_corr :
    corr (comparator : Input t m w r → ℝ) labels =
      2 * (q w m)^t - (2 * q w m - 1)^t := by
  have e (x : Input t m w r) : comparator x * labels x =
      2 * (∏ j, noneHit (x.1 j)) - ∏ j, factor (x.1 j) := by
    have h : (∏ j, noneHit (x.1 j)) * (∏ j, factor (x.1 j)) =
        ∏ j, noneHit (x.1 j) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro j _
      rcases binary (x.1 j) with he|he <;> norm_num [factor, he]
    unfold comparator labels
    linarith
  unfold corr
  simp_rw [e, uniform_prod, Law.const, Law.sub, Law.scale]
  rw [uniform_pi (fun (_ : Fin t) => (noneHit : GroupBits m w → ℝ)),
    uniform_pi (fun (_ : Fin t) => (factor : GroupBits m w → ℝ))]
  simp [noneHit_mean, factor_mean]

theorem balance (hw : 1 ≤ w) : ∃ m : ℕ,
    m ≤ 2^w ∧ 1/2 ≤ q w m ∧ q w m ≤ 1 ∧ |2 * q w m - 1| ≤ 2 * p w := by
  have hp : 0 < p w := by unfold p; positivity
  have hp' : p w ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw
  obtain ⟨m, hm, hq⟩ := exists_nat_pow_near_of_lt_one
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (show 0 < 1 - p w by linarith) (by linarith)
  have hu : q w m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  change 1/2 ≤ q w m at hq
  rw [pow_succ] at hm
  change q w m * (1-p w) < 1/2 at hm
  refine ⟨m, ?_, hq, hu, abs_le.mpr ⟨by linarith, by nlinarith⟩⟩
  have h1 : (1+p w)^m * q w m ≤ 1 := by
    unfold q
    rw [← mul_pow]
    apply pow_le_one₀ <;> nlinarith
  have h2 := one_add_mul_le_pow (show -2 ≤ p w by linarith) m
  have h3 : (m : ℝ)*p w ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ (1+p w)^m by positivity) (sub_nonneg.mpr hq)]
  rw [p, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul] at h3
  exact_mod_cast h3

end DNF.Tribes
