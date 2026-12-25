import DNF.ChipDivide

/-! Arithmetic on three unsigned bundles. Reduction divides each of the
three fields by the same computed gcd. In particular the circuit can
reuse a value many times without carrying unreduced denominators. -/
namespace DNF.Hardware
open Boolean

def encode (q : ℚ) : Fraction := (plus q,minus q,q.den)

def Small (n : ℕ) (q : ℚ) :=
  plus q < 2^n ∧ minus q < 2^n ∧ q.den < 2^n

theorem small {d n : ℕ} {q : ℚ} (h : Arithmetic.Sized d q) (l : d < n) : Small n q := by
  have k := Nat.pow_lt_pow_right (by decide : 1 < 2) l
  have a := h.1.trans_lt k
  exact ⟨by unfold plus; omega,by unfold minus; omega,h.2.trans_lt k⟩

namespace Chip
variable {n m u v d : ℕ} {q r : ℚ}

def p : Chip rat .digits := left
def negPart : Chip rat .digits := right ⋙ᶜ left
def den : Chip rat .digits := right ⋙ᶜ right

def changeSign : Chip rat rat := fork negPart (fork p den)

theorem run_changeSign (q : ℚ) : changeSign.run (encode q) = encode (-q) := by
  simp [changeSign,p,negPart,den,run,encode,Boolean.plus,Boolean.minus]

theorem small_neg (h : Small n q) : Small n (-q) := by
  simpa [Small,Boolean.plus,Boolean.minus] using And.intro h.2.1 (And.intro h.1 h.2.2)

def inverse (n : ℕ) : Chip rat rat :=
  let field := fun f => fork (f ⋙ᶜ isZero n) (fork (lit 0) den) ⋙ᶜ select n
  let a := fork p negPart ⋙ᶜ add n
  fork (field p) (fork (field negPart)
    (fork (a ⋙ᶜ isZero n) (fork (lit 1) a) ⋙ᶜ select n))

theorem run_inverse (h : Small n q) :
    (inverse n).run (encode q) = encode q⁻¹ ∧ Small n q⁻¹ := by
  obtain ⟨hp,hm,hd⟩ := h
  have l : Boolean.plus q + Boolean.minus q < 2^n := by
    unfold Boolean.plus Boolean.minus at *; omega
  have o : 1 < 2^n := lt_of_le_of_lt q.den_pos hd
  obtain ⟨a,b,c⟩ := inv_fields q
  constructor
  · simp only [inverse,p,negPart,den,run,encode,run_add hp hm,run_isZero hp,run_isZero hm,
      run_isZero l,run_select _ (Nat.two_pow_pos _) hd,run_select _ o l,decide_eq_true_eq,a,b,c]
  · rw [Small,a,b,c]; split_ifs <;> omega

/-- The arguments are the two *unsubtracted* parts of a numerator
and a positive denominator. -/
def normalize (n : ℕ) : Chip rat rat :=
  let a := fork p negPart ⋙ᶜ sub n ⋙ᶜ left
  let b := fork negPart p ⋙ᶜ sub n ⋙ᶜ left
  let g := fork (fork a b ⋙ᶜ add n) den ⋙ᶜ euclid n n
  let divideBy := fun (w : Chip rat .digits) =>
    fork (left ⋙ᶜ w) right ⋙ᶜ divide n n ⋙ᶜ left
  fork pass g ⋙ᶜ fork (divideBy a) (fork (divideBy b) (divideBy den))

theorem run_normalize (hu : u < 2^n) (hv : v < 2^n) (hd : d < 2^n) (pos : 0 < d)
    (eq : q = ((u:ℚ)-v)/d) :
    (normalize n).run (u,v,d) = encode q ∧ Small n q := by
  have hn : 1 ≤ n := by by_contra! e; rw [show n = 0 by omega,pow_zero] at hd; omega
  have s : u-v < 2^n := by omega
  have t : v-u < 2^n := by omega
  have z : u-v+(v-u) < 2^n := by omega
  have b : 0 < divisor u v d := Nat.gcd_pos_of_pos_right _ pos
  have a : divisor u v d < 2^n := (Nat.gcd_le_right _ pos).trans_lt hd
  obtain ⟨p₁,p₂,p₃⟩ := reduce_eq pos eq
  constructor
  · unfold divisor at a b p₁ p₂ p₃
    simp only [normalize,p,negPart,den,run,run_sub hu hv,run_sub hv hu,run_add s t,
      run_euclid hn z hd hd,run_divide s a b,run_divide t a b,run_divide hd a b,
      p₁,p₂,p₃,encode]
  · rw [Small,← p₁,← p₂,← p₃]
    exact ⟨(Nat.div_le_self _ _).trans_lt s,(Nat.div_le_self _ _).trans_lt t,
      (Nat.div_le_self _ _).trans_lt hd⟩

abbrev Pair := rat ×ₚ rat

def product (n : ℕ) (i j : Chip rat .digits) : Chip Pair .digits :=
  fork (left ⋙ᶜ i) (right ⋙ᶜ j) ⋙ᶜ multiply n n

def cross (n : ℕ) (i j k l : Chip rat .digits) : Chip Pair .digits :=
  fork (product n i j) (product n k l) ⋙ᶜ add (n+n)

def combine (n : ℕ) (a b : Chip Pair .digits) : Chip Pair rat :=
  fork a (fork b (product n den den)) ⋙ᶜ normalize (n+n+1)

def sum (n : ℕ) := combine n (cross n p den den p) (cross n negPart den den negPart)
def times (n : ℕ) := combine n (cross n p p negPart negPart) (cross n p negPart negPart p)

theorem product_lt {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) : a*b < 2^(n+n) := by
  rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb

theorem sum_lt {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) : a+b < 2^(n+1) := by
  rw [pow_succ]; omega

theorem run_sum (h : Small n q) (k : Small n r) :
    (sum n).run (encode q,encode r) = encode (q+r) ∧ Small (n+n+1) (q+r) := by
  obtain ⟨hp,hm,hd⟩ := h
  obtain ⟨kp,km,kd⟩ := k
  have a := product_lt hp kd
  have b := product_lt hd kp
  have c := product_lt hm kd
  have e := product_lt hd km
  simp only [sum,combine,cross,product,p,negPart,den,run,encode,run_multiply hp kd,
    run_multiply hd kp,run_multiply hm kd,run_multiply hd km,run_multiply hd kd,
    run_add a b,run_add c e]
  refine run_normalize (sum_lt a b) (sum_lt c e)
    (widen (product_lt hd kd) (Nat.le_succ _)) (Nat.mul_pos q.den_pos r.den_pos) ?_
  have i : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have j : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  conv_lhs => rw [← Boolean.fraction q,← Boolean.fraction r]
  push_cast; field_simp; ring

theorem run_times (h : Small n q) (k : Small n r) :
    (times n).run (encode q,encode r) = encode (q*r) ∧ Small (n+n+1) (q*r) := by
  obtain ⟨hp,hm,hd⟩ := h
  obtain ⟨kp,km,kd⟩ := k
  have a := product_lt hp kp
  have b := product_lt hm km
  have c := product_lt hp km
  have e := product_lt hm kp
  simp only [times,combine,cross,product,p,negPart,den,run,encode,run_multiply hp kp,
    run_multiply hm km,run_multiply hp km,run_multiply hm kp,run_multiply hd kd,
    run_add a b,run_add c e]
  refine run_normalize (sum_lt a b) (sum_lt c e)
    (widen (product_lt hd kd) (Nat.le_succ _)) (Nat.mul_pos q.den_pos r.den_pos) ?_
  conv_lhs => rw [← Boolean.fraction q,← Boolean.fraction r]
  push_cast; rw [div_mul_div_comm]; ring

theorem size_inverse (n : ℕ) : (inverse n).size ≤ 512*(n+1) := by
  simp only [inverse,p,negPart,den,size]
  have := size_isZero n; have := size_select n; have := size_add n; omega

theorem size_normalize (n : ℕ) : (normalize n).size ≤ 4096*(n+1)^3 := by
  simp only [normalize,p,negPart,den,size]
  nlinarith [size_sub n,size_add n,size_divide n n,size_euclid n n,Nat.zero_le (n^3),
    Nat.zero_le (n^2)]

theorem size_calc (n : ℕ) : (sum n).size ≤ 40000*(n+1)^3 ∧ (times n).size ≤ 40000*(n+1)^3 := by
  simp only [sum,times,combine,cross,product,p,negPart,den,size]
  constructor <;> nlinarith [size_normalize (n+n+1),size_add (n+n),size_multiply n n,
    Nat.zero_le (n^3),Nat.zero_le (n^2)]

end Chip
end DNF.Hardware
