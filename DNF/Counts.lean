import DNF.Learning
import DNF.ParityLearner

/-! Integer bounds on the sizes of the actual arrays. We give absolute
constants so the estimates can be used before taking any limits.
`dim` is the number of address bits, `over` its ceiling logarithm. -/
noncomputable section
open Finset Real
namespace DNF.Cost
open Bucket Update
variable {x y z r a b d e g s p m l j n L k : ℕ} {γ η ξ θ : ℝ}

def dim (n : ℕ) := Bucket.bits n + 1
def over (n : ℕ) := Nat.clog 2 (dim n)
def lg (k : ℕ) := Nat.clog 2 (k+1)

theorem pow2 (h : x ≤ y) : (2:ℕ)^x ≤ 2^y := Nat.pow_le_pow_right (by decide) h
theorem grow (h : x ≤ 2^y) (e : y ≤ z) : x ≤ 2^z := h.trans (pow2 e)
theorem times (h : x ≤ 2^a) (k : y ≤ 2^b) : x*y ≤ 2^(a+b) := by
  rw [pow_add]; exact Nat.mul_le_mul h k
theorem power (h : x ≤ 2^a) (j : ℕ) : x^j ≤ 2^(a*j) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left h _
theorem plus (h : x ≤ 2^a) (k : y ≤ 2^a) : x+y ≤ 2^(a+1) := by
  rw [pow_succ]; omega
theorem more (h : x ≤ 2^a) : x+1 ≤ 2^(a+1) := plus h (Nat.one_le_pow _ _ (by decide))
theorem ceil {v : ℝ} (h : v ≤ (2:ℝ)^a) : ⌈v⌉₊ ≤ 2^a :=
  Nat.ceil_le.mpr (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h)
theorem c2 (h : x ≤ 2^a) : Nat.clog 2 x ≤ a :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp h
theorem top (x : ℕ) : x ≤ 2^(Nat.clog 2 x) := Nat.le_pow_clog (by decide) _
theorem back (x : ℕ) : 2^(Nat.clog 2 x) ≤ 2*(x+1) := by
  by_cases h : 1 < x
  · have k := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have a := Nat.clog_pos (by decide : 1 < 2) h
    rw [← Nat.succ_pred_eq_of_pos a,pow_succ]; omega
  · rw [Nat.clog_of_right_le_one (by omega),pow_zero]; omega

theorem log_cap {x : ℝ} (h : x ≤ 2^s) : logCount x ≤ s :=
  Nat.cast_le.mpr (c2 (ceil h))

theorem shifts (n : ℕ) (hL : L ≤ 2^l) (θ : ℝ) :
    M (plan n L θ) ≤ 2^(2*l+over n+6) := by
  have b : bins L ≤ 2^(4+l*2+1) :=
    pow2 (c2 (more (times (by decide : 16 ≤ 2^4) (power hL _))))
  exact grow (more (times b (show dim n ≤ 2^over n from top _))) (by omega)

theorem buckets (n : ℕ) (hL : L ≤ 2^l) (hθ : 0 < θ) (ht : 1/θ ≤ 2^p) :
    (plan n L θ).l ≤ 2*l+over n+12+p*2 := by
  apply c2
  apply ceil
  have hm : (M (plan n L θ):ℝ) ≤ 2^(2*l+over n+6) := by exact_mod_cast shifts n hL θ
  change 64*(M (plan n L θ):ℝ)/θ^2 ≤ _
  rw [show 2*l+over n+12+p*2 = 6+(2*l+over n+6)+p*2 by omega,
      pow_add,pow_add (2:ℝ) 6,pow_mul,show (2:ℝ)^6 = 64 by norm_num,
      show 64*(M (plan n L θ):ℝ)/θ^2 = 64*M (plan n L θ)*(1/θ)^2 by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num))
    (pow_le_pow_left₀ (by positivity) ht _) (by positivity) (by positivity)

theorem repeats (ht : 0 < θ) (h : 1/θ ≤ 2^p) (q : 1/ξ ≤ 2^s) :
    repetitions θ ξ ≤ s+p*2 := by
  apply c2
  apply ceil
  rw [pow_add,pow_mul,show 1/(ξ*θ^2) = (1/ξ)*(1/θ)^2 by ring]
  exact (mul_le_mul_of_nonneg_right q (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity))

/-- Lemma `lem:bucket`. The bound is polynomial in L, the address width
and inverse threshold, and linear in the confidence logarithm. -/
theorem bucket (n : ℕ) (hL : L ≤ 2^l) (ht : 0 < θ) (h : 1/θ ≤ 2^p) (q : 1/ξ ≤ 2^s) :
    let P := plan n L θ
    let J := repetitions θ ξ
    Fintype.card (Fin J × Position P) ≤
      (s+p*2)*2^(4*l+2*over n+18+p*2) ∧
    J*2^P.l ≤ (s+p*2)*2^(2*l+over n+12+p*2) := by
  dsimp only
  rw [queries]
  have le := repeats ht h q
  have b := pow2 (buckets n hL ht h)
  exact ⟨Nat.mul_le_mul le (grow (times (shifts n hL θ) b) (by omega)),Nat.mul_le_mul le b⟩

theorem stages (hg : 0 < γ) (h : 1/γ ≤ 2^g) : rounds γ ≤ 2^(2*g+2) := by
  refine grow (more (ceil (a := 1+g*2) ?_)) (by omega)
  rw [pow_add,pow_mul,pow_one,show 2/γ^2 = 2*(1/γ)^2 by ring]
  gcongr

theorem slack (hg : 0 < γ) (h : 1/γ ≤ 2^g) (he : 1/η ≤ 2^e) :
    1/allowance γ η ≤ 2^(2*g+3+e) := by
  have cap : (rounds γ:ℝ) ≤ 2^(2*g+2) := by exact_mod_cast stages hg h
  rw [allowance,one_div_div,show 2*g+3+e = 1+(2*g+2)+e by omega,pow_add,pow_add,pow_one]
  rw [← mul_one_div (2*rounds γ:ℝ)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2*rounds γ)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by norm_num)) (by positivity))

theorem checks_limit (hg : 0 < γ) (h : 1/γ ≤ 2^g) (hp : 0 < ξ) (q : 1/ξ ≤ 2^s)
    (_mx : 0 < x) (hx : x ≤ 2^m) :
    checks γ ξ x ≤ (1+m+s)*2^(5+g*2)+1 := by
  have e : (x:ℝ) ≤ 2^m := by exact_mod_cast hx
  have t : 2*x/ξ ≤ (2:ℝ)^(1+m+s) := by
    rw [pow_add,pow_add,pow_one,← mul_one_div (2*x:ℝ)]
    gcongr
  have le := log_cap t
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  rw [show logCount (2*x/ξ)/(2*(γ/8)^2) = logCount (2*x/ξ)*(32*(1/γ)^2) by ring]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_mul,show (2:ℝ)^5=32 by norm_num]
  exact (mul_le_mul_of_nonneg_right le (by positivity)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h _) (by norm_num)) (by positivity))

theorem length {P I : Type} [Fintype P] [Fintype I] [Nonempty I] (hg : 0 < γ)
    (h : 1/γ ≤ 2^g) (hp : 0 < η) (he : 1/η ≤ 2^e)
    (hi : Fintype.card I ≤ 2^m) (hq : Fintype.card P ≤ 2^p)
    (hm : 1+m+(2*g+3+e) ≤ 2^s) :
    Search.length P I γ η ≤ 2^(2*g+3+max p (s+(5+g*2)+1)) := by
  rw [Search.length,Search.width_eq]
  have c := checks_limit hg h (allow_pos γ hp) (slack hg h he) Fintype.card_pos hi
  have a := c.trans (more (times hm (le_refl _)))
  exact grow (times (stages hg h) (plus (grow hq (le_max_left _ _))
    (grow a (le_max_right _ _)))) (by omega)

theorem absorb (n j r : ℕ) (hj : j ≤ 2^r) :
    over n * j ≤ (2*r+2)*j + 8*dim n := by
  let y := over n
  by_cases h : y ≤ 2*r+2
  · exact (Nat.mul_le_mul_right j h).trans (Nat.le_add_right _ _)
  have hj' : j ≤ 2^(y/2) := grow hj (by omega)
  have hy : y ≤ 2^(y/2+1) := by
    rw [pow_succ]; have := Nat.lt_two_pow_self (n := y/2); omega
  have u := grow (times hy hj') (show y/2+1+y/2 ≤ y+1 by omega)
  have e : 2^y ≤ 2*(dim n+1) := back _
  have d : 1 ≤ dim n := Nat.succ_pos _
  rw [pow_succ] at u
  change y*j ≤ _
  omega

theorem expand (n : ℕ) : 2^dim n ≤ 8*(n+2) := by
  unfold dim Bucket.bits
  rw [pow_succ]; have := back (2+n); omega

end DNF.Cost
