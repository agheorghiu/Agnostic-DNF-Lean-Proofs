import DNF.Calibration

/-! Rational height.  A pair witnessing `Fits d` needs at most `d+1`
magnitude bits per integer. The sign of the denominator is immaterial.
Bounds are additive in the size of a formula. At a sharing binder we
use the actual precision of the stored array. -/
noncomputable section
namespace DNF.Arithmetic
variable {a b R : ℕ} {x y : ℝ}

def Fits (d : ℕ) (x : ℝ) :=
  ∃ p q : ℤ, |p| ≤ 2^d ∧ |q| ≤ 2^d ∧ q ≠ 0 ∧ x = (p:ℝ)/q

namespace Fits

theorem up (h : Fits a x) (e : a ≤ b) : Fits b x := by
  obtain ⟨p,q,hp,hq,n,rfl⟩ := h
  have le := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) e
  exact ⟨p,q,hp.trans le,hq.trans le,n,rfl⟩

theorem zero : Fits a 0 :=
  ⟨0,1,by simp,by simpa using one_le_pow₀ (n := a) (by decide : (1:ℤ) ≤ 2),
    one_ne_zero,by simp⟩

theorem one : Fits a 1 := by
  have h := one_le_pow₀ (n := a) (by decide : (1:ℤ) ≤ 2)
  exact ⟨1,1,by simpa using h,by simpa using h,one_ne_zero,by simp⟩

theorem neg (h : Fits a x) : Fits a (-x) := by
  obtain ⟨p,q,hp,hq,n,rfl⟩ := h
  exact ⟨-p,q,by simpa using hp,hq,n,by simp [neg_div]⟩

theorem abs (h : Fits a x) : Fits a |x| := by
  rcases le_total 0 x with e|e
  · rwa [abs_of_nonneg e]
  · rw [abs_of_nonpos e]; exact h.neg

theorem clip (h : Fits a x) : Fits a (DNF.clip x) := by
  simp only [DNF.clip,min_def,max_def]
  split_ifs <;> first | exact h | exact one | exact one.neg

theorem sign (h : x = 1 ∨ x = -1) : Fits a x := by
  rcases h with rfl|rfl
  · exact one
  · exact one.neg

theorem indicator (p : Prop) : Fits a (event p) := by
  unfold event; split
  · exact one
  · exact zero

theorem times {p q : ℤ} (hp : |p| ≤ 2^a) (hq : |q| ≤ 2^b) : |p*q| ≤ 2^(a+b) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul hp hq (abs_nonneg _) (by positivity)

theorem mul (h : Fits a x) (k : Fits b y) : Fits (a+b) (x*y) := by
  obtain ⟨p,q,hp,hq,n,rfl⟩ := h
  obtain ⟨r,s,hr,hs,m,rfl⟩ := k
  exact ⟨p*r,q*s,times hp hr,times hq hs,mul_ne_zero n m,by simp [div_mul_div_comm]⟩

theorem inv (h : Fits a x) : Fits a x⁻¹ := by
  obtain ⟨p,q,hp,hq,n,rfl⟩ := h
  by_cases e : p = 0
  · simpa [e] using (zero (a := a))
  exact ⟨q,p,hq,hp,e,by rw [inv_div]⟩

theorem add (h : Fits a x) (k : Fits b y) : Fits (a+b+1) (x+y) := by
  obtain ⟨p,q,hp,hq,n,rfl⟩ := h
  obtain ⟨r,s,hr,hs,m,rfl⟩ := k
  refine ⟨p*s+q*r,q*s,?_,?_,mul_ne_zero n m,?_⟩
  · rw [pow_succ,mul_two]
    exact (abs_add_le _ _).trans (add_le_add (times hp hs) (times hq hr))
  · exact (times hq hs).trans (pow_le_pow_right₀ (by decide) (Nat.le_succ _))
  · push_cast
    rw [div_add_div _ _ (by exact_mod_cast n) (by exact_mod_cast m)]

theorem nat {m : ℕ} (h : m ≤ 2^a) : Fits a (m:ℝ) := by
  refine ⟨m,1,?_,by simpa using one_le_pow₀ (n := a) (by decide : (1:ℤ) ≤ 2),
    one_ne_zero,by simp⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast h

theorem grid {B : ℕ} [NeZero B] (h : ∃ j : ℤ, x*B = (j:ℝ)) (hx : |x| ≤ 1)
    (hb : B ≤ 2^a) : Fits a x := by
  obtain ⟨p,e⟩ := h
  have n : (0:ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  have b : |(B:ℤ)| ≤ 2^a := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb
  refine ⟨p,B,le_trans ?_ b,b,by exact_mod_cast NeZero.ne B,?_⟩
  · have k : |(p:ℝ)| ≤ |(B:ℝ)| := by
      rw [← e,abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx
    exact_mod_cast k
  · simp only [Int.cast_natCast]; exact (eq_div_iff n.ne').mpr e

end Fits

abbrev Compact (R : ℕ) := Fits (16*R)

theorem power_limit {m : ℕ} (h : m ≤ R) : m ≤ 2^R :=
  h.trans Nat.lt_two_pow_self.le

theorem natural {m : ℕ} (h : m ≤ R) : Compact R (m:ℝ) :=
  (Fits.nat (power_limit h)).up (by omega)

theorem two [hr : Fact (4 ≤ R)] : Compact R 2 := by
  simpa using natural (show 2 ≤ R by have := hr.out; omega)

theorem ratio {p q : ℕ} (hp : p ≤ 2^(8*R)) (hq : q ≤ 2^(8*R)) :
    Compact R ((p:ℝ)/q) := by
  rw [div_eq_mul_inv]
  exact ((Fits.nat hp).mul (Fits.nat hq).inv).up (by omega)

theorem fraction_step {B : ℕ} (hb : B ≤ R) (γ : ℝ) (h : γ = 1/B)
    [hr : Fact (4 ≤ R)] : Compact R γ ∧ Compact R (3*γ/4) := by
  subst γ
  have u := hr.out
  have a : B ≤ 2^R := power_limit hb
  have e : 4*B ≤ 2^(8*R) := by
    rw [show 4 = (2:ℕ)^2 by decide]
    exact (Nat.mul_le_mul_left _ a).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · simpa using ratio (R := R) (p := 1) (q := B) (one_le_pow₀ (by decide))
      (by omega)
  · convert ratio (R := R) (p := 3) (q := 4*B)
      ((show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))) e using 1
    push_cast
    simp only [div_eq_mul_inv,mul_inv]
    ring

end DNF.Arithmetic
