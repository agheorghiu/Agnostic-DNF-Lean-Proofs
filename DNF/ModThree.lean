import DNF.Restrictions
import DNF.Fourier

/-! The distribution in De, Etesami, Trevisan and Tulsiani, Lemma 5.8.
On the active bits its density relative to uniform is the indicator of
nonzero weight modulo three, divided by its mean. We prove the parity
bound directly by following the three possible residues through one bit. -/
noncomputable section
open Finset
namespace DNF.DETT
open Restriction
variable {m : ℕ}

def weight (x : Word m) : ℕ := ∑ i, (x i).toNat

def hit (k : ℕ) (x : Word m) := event ((weight x + k) % 3 = 0)

private theorem triple (k : ℕ) (x : Word m) :
    hit k x + hit (k+1) x + hit (k+2) x = 1 := by
  unfold hit event
  split_ifs <;> first | norm_num1; done | omega

private theorem head_avg (f : Word (m+1) → ℝ) :
    (uniform _).avg f =
      ((uniform (Word m)).avg (fun x => f (Fin.cons false x)) +
       (uniform (Word m)).avg (fun x => f (Fin.cons true x))) / 2 := by
  rw [← uniform_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Bool)) f, uniform_prod]
  change (uniform Bool).avg (fun b => (uniform (Word m)).avg
    (fun x => f (Fin.cons b x))) = _
  simp only [uniform, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, add_comm]

private theorem hit_cons (k : ℕ) (b : Bool) (x : Word m) :
    hit k (Fin.cons b x) = hit (k+b.toNat) x := by
  simp only [hit, weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  congr 3
  omega

def prob (m k : ℕ) := (uniform (Word m)).avg (hit k)

private theorem prob_succ (m k : ℕ) :
    prob (m+1) k = (1 - prob m (k+2)) / 2 := by
  unfold prob
  rw [head_avg, ← Law.add]
  simp only [hit_cons, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  have h := (uniform (Word m)).congr (triple (m := m) k)
  rw [Law.add, Law.const] at h
  linarith

theorem prob_upper (hm : 1 ≤ m) (k : ℕ) : prob m k ≤ 1/2 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [prob_succ]
    have : 0 ≤ prob m (k+2) := Law.ge _ fun _ => event_nonneg _
    linarith

theorem prob_lower (hm : 2 ≤ m) (k : ℕ) : 1/4 ≤ prob m k := by
  cases m with
  | zero => omega
  | succ m =>
    rw [prob_succ]
    linarith [prob_upper (m := m) (by omega) (k+2)]

-- Subtracting 1/3 makes the three shifted coefficients sum to zero,
-- including at the constant frequency.
private def coeff (s : Word m) (k : ℕ) :=
  (Walsh.cube m).hat (fun x => hit k x - 1/3) s

private theorem coeff_triple (s : Word m) (k : ℕ) :
    coeff s (k+2) = -coeff s k - coeff s (k+1) := by
  unfold coeff Walsh.hat corr
  rw [← Law.neg, ← Law.sub]
  apply Law.congr
  intro x
  linear_combination (Walsh.cube m).χ s x * triple k x

private theorem coeff_succ (s : Word (m+1)) (k : ℕ) :
    coeff s k = (coeff (Fin.tail s) k +
      Walsh.bit.χ (s 0) true * coeff (Fin.tail s) (k+1)) / 2 := by
  have χ (b : Bool) (x : Word m) :
      (Walsh.cube (m+1)).χ s (Fin.cons b x) =
        Walsh.bit.χ (s 0) b * (Walsh.cube m).χ (Fin.tail s) x := by
    simp only [Walsh.cube, Walsh.power, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail]
  have h : Walsh.bit.χ (s 0) false = 1 := by cases s 0 <;> rfl
  unfold coeff Walsh.hat corr
  rw [head_avg, ← Law.scale]
  simp only [χ, hit_cons, Bool.toNat_false, Bool.toNat_true, Nat.add_zero, h, one_mul]
  congr 2
  exact Law.congr _ fun _ => by ring

-- For consecutive coefficients a,b the third is -a-b. The quadratic
-- form a²+ab+b² contracts by 1/4 or 3/4 according to the parity bit.
private def energy (a b : ℝ) := a^2 + a*b + b^2

private theorem decay (s : Word m) :
    energy (coeff s 0) (coeff s 1) ≤ (1/3)*(3/4:ℝ)^m := by
  induction m with
  | zero =>
    have h (k : ℕ) : coeff s k = event (k % 3 = 0) - 1/3 := by
      simp [coeff, Walsh.hat, corr, hit, weight, Walsh.cube, Walsh.power, Law.const]
    norm_num [h, energy, event]
  | succ m ih =>
    rw [coeff_succ s 0, coeff_succ s 1, coeff_triple (Fin.tail s) 0, pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (Fin.tail s)) (by norm_num))
    generalize coeff (Fin.tail s) 0 = a
    generalize coeff (Fin.tail s) 1 = b
    cases h : s 0 <;> norm_num [Walsh.bit, energy] <;>
      nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]

private theorem coeff_bound (s : Word m) : |coeff s 0| ≤ (7/8:ℝ)^m := by
  have h := decay s
  unfold energy at h
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3/4:ℝ) ≤ (7/8)^2) m
  rw [← pow_mul, mul_comm 2, pow_mul] at hp
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith [sq_nonneg (coeff s 0 + 2*coeff s 1)]

/-- The centered density `Z = D/U - 1` on the active bits. -/
def center (x : Word m) := (1 - hit 0 x) / (1 - prob m 0) - 1

theorem center_bounded (hm : 1 ≤ m) : Bounded (center : Word m → ℝ) := by
  have h := prob_upper hm 0
  intro x
  rw [center, abs_le]
  have l : 0 ≤ hit 0 x := event_nonneg _
  have u : hit 0 x ≤ 1 := event_le _
  have p : 0 < 1 - prob m 0 := by linarith
  have a := div_nonneg (sub_nonneg.mpr u) p.le
  have b : (1 - hit 0 x) / (1 - prob m 0) ≤ 2 := (div_le_iff₀ p).mpr (by linarith)
  constructor <;> linarith

theorem center_mean (hm : 1 ≤ m) : (uniform (Word m)).avg center = 0 := by
  unfold center
  rw [Law.sub, Law.div, Law.sub, Law.const]
  change (1 - prob m 0) / (1 - prob m 0) - 1 = 0
  rw [div_self (by linarith [prob_upper hm 0]), sub_self]

/-- A quantitative form of DETT Lemma 5.8. Centering also gives a
bound at the empty parity, where the coefficient is exactly zero. -/
theorem small_bias (hm : 1 ≤ m) (s : Word m) :
    |(Walsh.cube m).hat center s| ≤ 2*(7/8:ℝ)^m := by
  by_cases hs : s = (Walsh.cube m).dc
  · rw [hs, Walsh.hat_dc, center_mean hm, abs_zero]
    positivity
  have hz := (Walsh.cube m).hat_one s
  rw [if_neg (Ne.symm hs)] at hz
  have h : (Walsh.cube m).hat center s = -coeff s 0 / (1 - prob m 0) := by
    unfold Walsh.hat corr at hz
    simp only [one_mul] at hz
    simp only [center, coeff, Walsh.hat, corr, sub_mul, div_mul_eq_mul_div, one_mul,
      Law.sub, Law.div, Law.scale, hz, zero_sub, sub_zero, zero_div, mul_zero]
  have p : 1/2 ≤ 1 - prob m 0 := by linarith [prob_upper hm 0]
  rw [h, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 - prob m 0),
    div_le_iff₀ (by linarith)]
  nlinarith [coeff_bound s, mul_le_mul_of_nonneg_left p
    (by positivity : (0:ℝ) ≤ (7/8:ℝ)^m)]

end DNF.DETT
