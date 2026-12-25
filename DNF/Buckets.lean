import DNF.Shifts
import DNF.Restrictions

/-! The Walsh transform on an affine subspace. The argument handles
arbitrary matrices; in particular no rank assumption is required. -/
noncomputable section
open Finset
namespace DNF.Bucket
open Restriction Walsh Walsh.Shift
variable {n l : ℕ}

abbrev Matrix (n l : ℕ) := Fin l → Word n
abbrev Seed (n l : ℕ) := Matrix n l × Word n
abbrev χ {n : ℕ} := (cube n).χ
abbrev plus {n : ℕ} := (cubeShift n).add

def code (s x : Word n) : Bool := decide (χ s x = -1)

theorem code_bit (s x : Word n) (b : Bool) :
    bit.χ b (code s x) = if b then χ s x else 1 := by
  rcases (cube n).sign s x with h|h <;> cases b <;> norm_num [bit,code,h]

def hash (R : Matrix n l) (s : Word n) : Word l := fun j => code s (R j)
def mat (R : Matrix n l) (z : Word l) : Word n := fun i => code z (fun j => R j i)

theorem transpose (R : Matrix n l) (z : Word l) (s : Word n) :
    χ s (mat R z) = χ (hash R s) z := by
  rw [show χ (hash R s) z = χ z (hash R s) from (cube l).symm _ _]
  change (∏ i, bit.χ (s i) (code z (fun j => R j i))) =
    ∏ j, bit.χ (z j) (code s (R j))
  simp_rw [code_bit]
  have h (i : Fin n) :
      (if s i then χ z (fun j => R j i) else 1) =
        ∏ j, if z j then bit.χ (s i) (R j i) else 1 := by
    cases hi : s i
    · simp [bit]
    · simp only [Bool.true_eq, if_true]
      change (∏ j, bit.χ (z j) (R j i)) = _
      apply prod_congr rfl
      intro j _
      cases z j <;> rfl
  simp_rw [h]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => by cases z j <;> simp; rfl

theorem collision {s t : Word n} (hne : s ≠ t) :
    (uniform (Matrix n l)).prob (fun R => hash R s = hash R t) = (1/2:ℝ)^l := by
  have point (x : Word n) : event (code s x = code t x) = (1 + χ s x * χ t x)/2 := by
    rcases (cube n).sign s x with h|h <;> rcases (cube n).sign t x with k|k <;>
      norm_num [event, code, h, k]
  have h : (uniform (Word n)).avg (fun x => event (code s x = code t x)) = 1/2 := by
    simp_rw [point, Law.div, Law.add, Law.const]
    change (1 + corr (χ s) (χ t)) / 2 = _
    rw [(cube n).orth, if_neg hne, add_zero]
  rw [prob_event]
  have e (R : Matrix n l) : event (hash R s = hash R t) =
      ∏ j, event (code s (R j) = code t (R j)) := by
    rw [prod_event, funext_iff]; rfl
  simp_rw [e]
  rw [uniform_pi (fun (_ : Fin l) x => event (code s x = code t x))]
  simp [h]

def site (r : Seed n l) (t : Word n) (z : Word l) := plus r.2 (plus t (mat r.1 z))

theorem marginal (t : Word n) (z : Word l) (g : Word n → ℝ) :
    (uniform (Seed n l)).avg (fun r => g (site r t z)) = (uniform _).avg g := by
  rw [uniform_prod]
  simp only [site, (cubeShift n).uniform_add, Law.const]

def read (data : Word l → ℝ) (a : Word l) := (cube l).hat data a

theorem bucket_identity (f : Word n → ℝ) (r : Seed n l) (t : Word n) (a : Word l) :
    read (fun z => f (site r t z)) a =
      ∑ s, ((cube n).hat f s * χ s t * event (hash r.1 s = a)) * χ s r.2 := by
  have h (s : Word n) (z : Word l) :
      (cube n).hat f s * χ s (site r t z) * χ a z =
        ((cube n).hat f s * χ s t * χ s r.2) * (χ (hash r.1 s) z * χ a z) := by
    have hmul (s x y : Word n) : χ s (plus x y) = χ s x * χ s y := (cubeShift n).mul _ _ _
    rw [site, hmul, hmul, transpose]
    ring
  change (uniform _).avg (fun z => f (site r t z) * χ a z) = _
  simp_rw [← fun z => (cube n).inverse f (site r t z), sum_mul, h, Law.sum, Law.scale]
  apply sum_congr rfl
  intro s _
  have he : (uniform _).avg (fun z => χ (hash r.1 s) z * χ a z) =
      event (hash r.1 s = a) := by
    by_cases hs : hash r.1 s = a <;> simpa [hs,event] using (cube l).orth (hash r.1 s) a
  rw [he]; ring

def error (f : Word n → ℝ) (s t : Word n) (r : Seed n l) :=
  read (fun z => f (site r t z)) (hash r.1 s) - (cube n).hat f s * χ s t * χ s r.2

theorem squared_error (f : Word n → ℝ) (s t : Word n) :
    (uniform (Seed n l)).avg (fun r => error f s t r ^ 2) =
      (1/2:ℝ)^l * ∑ u ∈ univ.erase s, (cube n).hat f u ^ 2 := by
  let A := fun (R : Matrix n l) (u : Word n) =>
    (cube n).hat f u * χ u t * event (hash R u = hash R s)
  have e (R : Matrix n l) (x : Word n) : error f s t (R,x) =
      ∑ u ∈ univ.erase s, A R u * χ u x := by
    rw [sum_erase_eq_sub (mem_univ s), error, bucket_identity]
    simp [A]
  have coef (R : Matrix n l) (u : Word n) :
      (cube n).hat (fun x => error f s t (R,x)) u = if u = s then 0 else A R u := by
    calc
      _ = ∑ v ∈ univ.erase s, A R v * corr (χ v) (χ u) := by
        simp only [hat, corr, e, sum_mul, mul_assoc, Law.sum, Law.scale]
      _ = _ := by
        by_cases hu : u = s <;> simp [hu,(cube n).orth]
  have value (R : Matrix n l) :
      (uniform _).avg (fun x => error f s t (R,x)^2) =
      ∑ u ∈ univ.erase s, (cube n).hat f u ^ 2 * event (hash R u = hash R s) := by
    rw [← (cube n).energy (fun x => error f s t (R,x)),
      ← add_sum_erase _ _ (mem_univ s), coef, if_pos rfl]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
    apply sum_congr rfl
    intro u hu
    rw [coef, if_neg (mem_erase.mp hu).1]
    unfold A
    rw [mul_pow, mul_pow, (cube n).square]
    by_cases hh : hash R u = hash R s <;> simp [hh]
  rw [uniform_prod]
  simp_rw [value, Law.sum, Law.scale, mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [← prob_event, collision (mem_erase.mp hu).1, mul_comm]

theorem error_bound {f : Word n → ℝ} (hf : Bounded f) (s t : Word n)
    {θ : ℝ} (hθ : 0 < θ) :
    (uniform (Seed n l)).prob (fun r => θ/2 ≤ |error f s t r|) ≤
      (1/2:ℝ)^l * 4/θ^2 := by
  let μ := uniform (Seed n l)
  have h := μ.markov (f := fun r => error f s t r ^ 2)
    (fun _ => sq_nonneg _) ((θ/2)^2)
  rw [show μ = uniform (Seed n l) from rfl, squared_error] at h
  have ha := ((sum_le_sum_of_subset_of_nonneg (erase_subset s univ)
    (fun u _ _ => sq_nonneg ((cube n).hat f u))).trans ((cube n).energy_le hf))
  apply le_of_mul_le_mul_left _ (show 0 < (θ/2)^2 by positivity)
  refine le_trans ?_ (h.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Law.prob_mono
    intro r hr
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : (0:ℝ)≤θ/2) hr 2
  · exact (mul_le_of_le_one_right (by positivity) ha).trans_eq (by field_simp; ring)

end DNF.Bucket
