import DNF.ChipFraction

/-! Compilation of the scalar instruction set. A selector needs only
the chosen operand to be valid, as required by a conditional whose
unselected branch may exceed the precision of the circuit. -/
namespace DNF.Hardware.Chip
open Arithmetic
variable {X : Port} {n a b : ℕ} {q r : ℚ}

theorem select_exact (u : Bool) (h : (if u then a else b) < 2^n) :
    (select n).run (u,a,b) = if u then a else b := by
  induction n generalizing a b with
  | zero => simp only [select,run,Port.Value]; rw [pow_zero] at h; omega
  | succ n ih =>
    have l := half _ h
    rw [ite_div] at l
    simp only [select,x,y,run,run_gate,ih l]
    cases u <;> simp [digit,Port.Value] <;> omega

def choose (n : ℕ) : Chip (.pin ×ₚ Pair) rat :=
  let part := fun (f : Chip rat .digits) =>
    fork left (fork (right ⋙ᶜ left ⋙ᶜ f) (right ⋙ᶜ right ⋙ᶜ f)) ⋙ᶜ select n
  fork (part p) (fork (part negPart) (part den))

theorem run_choose {i j : Fraction} (u : Bool) (h : Small n q)
    (eq : (if u then i else j) = encode q) :
    (choose n).run (u,i,j) = encode q := by
  have e (f : Fraction → ℕ) : (if u then f i else f j) = f (encode q) := by
    rw [← eq]; cases u <;> rfl
  obtain ⟨hp,hm,hd⟩ := h
  have a := select_exact (a := i.1) (b := j.1) u (by rw [e Prod.fst]; exact hp : _ < 2^n)
  have b := select_exact (a := i.2.1) (b := j.2.1) u
    (by rw [e (fun v => v.2.1)]; exact hm : _ < 2^n)
  have c := select_exact (a := i.2.2) (b := j.2.2) u
    (by rw [e (fun v => v.2.2)]; exact hd : _ < 2^n)
  simp only [choose,p,negPart,den,run,a,b,c]
  rw [← eq]; cases u <;> rfl

theorem run_if (u : Bool) (h : Small n q) (k : Small n r) :
    (choose n).run (u,encode q,encode r) = encode (if u then q else r) := by
  apply run_choose
  · split <;> assumption
  · split <;> rfl

def number (a : ℕ) : Chip X rat := fork (lit a) (fork (lit 0) (lit 1))
def indicator : Chip .pin rat := fork (fork pass (lit 0) ⋙ᶜ push) (fork (lit 0) (lit 1))

theorem run_number (i : ℕ) (u : X.Value) : (number (X := X) i).run u = encode i := by
  simp [number,run,encode,Boolean.plus,Boolean.minus]

theorem run_indicator (b : Bool) : indicator.run b = encode (if b then 1 else 0) := by
  cases b <;> rfl

theorem small_one (hn : 1 ≤ n) : Small n 1 := small (d := 0) (by norm_num [Sized]) hn

def positive (n : ℕ) : Chip rat .pin := negPart ⋙ᶜ isZero n
def le (n : ℕ) : Chip Pair .pin :=
  fork right (left ⋙ᶜ changeSign) ⋙ᶜ sum n ⋙ᶜ positive (n+n+1)
def flip : Chip Pair Pair := fork right left
def equal (n : ℕ) : Chip Pair .pin :=
  gate (fun a b _ => a && b) (le n) (flip ⋙ᶜ le n) (fixed false)
def isOne (n : ℕ) : Chip rat .pin := fork pass (number 1) ⋙ᶜ equal n
def lower (n : ℕ) : Chip rat rat :=
  fork pass (number 1) ⋙ᶜ fork (le n) pass ⋙ᶜ choose n
def upper (n : ℕ) : Chip rat rat :=
  fork (number 1 ⋙ᶜ changeSign) pass ⋙ᶜ fork (le n) flip ⋙ᶜ choose n

theorem run_positive (h : Small n q) : (positive n).run (encode q) = decide (0 ≤ q) := by
  have eq : Boolean.minus q = 0 ↔ 0 ≤ q := by
    rw [← Rat.num_nonneg]; unfold Boolean.minus; omega
  simp only [positive,negPart,run,encode,run_isZero h.2.1,eq]

theorem run_le (h : Small n q) (k : Small n r) :
    (le n).run (encode q,encode r) = decide (q ≤ r) := by
  obtain ⟨e,s⟩ := run_sum k (small_neg h)
  simp only [le,run,run_changeSign,e,run_positive s]
  simp [← sub_eq_add_neg]

theorem run_equal (h : Small n q) (k : Small n r) :
    (equal n).run (encode q,encode r) = decide (q = r) := by
  simp only [equal,flip,run_gate,run,run_le h k,run_le k h]
  exact Bool.eq_iff_iff.mpr (by simp [le_antisymm_iff])

theorem run_isOne (hn : 1 ≤ n) (h : Small n q) :
    (isOne n).run (encode q) = decide (q = 1) := by
  simp only [isOne,run,run_number,Nat.cast_one,run_equal h (small_one hn)]

theorem run_lower (hn : 1 ≤ n) (h : Small n q) :
    (lower n).run (encode q) = encode (min q 1) := by
  simp only [lower,run,run_number,Nat.cast_one,run_le h (small_one hn),
    run_if _ h (small_one hn),decide_eq_true_eq,min_def]

theorem run_upper (hn : 1 ≤ n) (h : Small n q) :
    (upper n).run (encode q) = encode (max (-1) q) := by
  have k := small_neg (small_one hn)
  simp only [upper,flip,run,run_number,Nat.cast_one,run_changeSign,run_le k h,
    run_if _ h k,decide_eq_true_eq,max_def]

def operation (n : ℕ) : Op → Chip Pair rat
  | .add => sum n
  | .sub => fork left (right ⋙ᶜ changeSign) ⋙ᶜ sum n
  | .mul => times n
  | .div => fork left (right ⋙ᶜ inverse n) ⋙ᶜ times n
  | .lt => flip ⋙ᶜ le n ⋙ᶜ invert ⋙ᶜ indicator
  | .le => le n ⋙ᶜ indicator
  | .eq => equal n ⋙ᶜ indicator
  | .clip => left ⋙ᶜ lower n ⋙ᶜ upper n
  | .sign => left ⋙ᶜ fork (positive n) (fork (number 1) (number 1 ⋙ᶜ changeSign)) ⋙ᶜ choose n
  | .abs => left ⋙ᶜ fork (positive n) (fork pass changeSign) ⋙ᶜ choose n
  | .neg => left ⋙ᶜ changeSign

theorem run_operation (o : Op) (hn : 1 ≤ n) (h : Small n q) (k : Small n r) :
    (operation n o).run (encode q,encode r) = encode (o.apply q r) := by
  cases o <;> simp only [operation,Op.apply,run]
  · exact (run_sum h k).1
  · rw [run_changeSign,(run_sum h (small_neg k)).1,sub_eq_add_neg]
  · exact (run_times h k).1
  · obtain ⟨e,w⟩ := run_inverse k
    rw [e,(run_times h w).1,div_eq_mul_inv]
  · simp [flip,run,run_le k h,invert,run_gate,run_indicator]
  · simp only [run_le h k,run_indicator,decide_eq_true_eq]
  · simp only [run_equal h k,run_indicator,decide_eq_true_eq]
  · have w : Small n (min q 1) := by rw [min_def]; split; exact h; exact small_one hn
    rw [run_lower hn h,run_upper hn w]
  · have w := small_one hn
    simp only [run_number,Nat.cast_one,run_changeSign,run_positive h,run_if _ w (small_neg w),
      decide_eq_true_eq]
  · simp only [run_changeSign,run_positive h,run_if _ h (small_neg h),decide_eq_true_eq]
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by linarith)]
  · exact run_changeSign _

def cost (n : ℕ) := 100000*(n+1)^3

theorem size_choose (n : ℕ) : (choose n).size ≤ 200*(n+1) := by
  simp only [choose,p,negPart,den,size]; have := size_select n; omega

theorem size_le (n : ℕ) : (le n).size ≤ 41000*(n+1)^3 := by
  simp only [le,positive,negPart,changeSign,p,den,size]
  nlinarith [(size_calc n).1,size_isZero (n+n+1),Nat.zero_le (n^3),Nat.zero_le (n^2)]

theorem size_condition (n : ℕ) : (isOne n).size + (choose n).size + 10 ≤ cost n := by
  simp only [isOne,equal,flip,number,size,size_gate,cost]
  nlinarith [size_le n,size_choose n,Nat.zero_le (n^3),Nat.zero_le (n^2)]

theorem size_operation (n : ℕ) (o : Op) : (operation n o).size + 10 ≤ cost n := by
  have c := size_choose n
  have z := size_isZero n
  have i := size_inverse n
  have v := size_le n
  obtain ⟨s,t⟩ := size_calc n
  have a : n+1 ≤ (n+1)^3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 3)
  cases o <;> simp only [operation,lower,upper,positive,indicator,number,changeSign,p,
    negPart,den,flip,equal,invert,size_gate,size,cost] <;> omega

end DNF.Hardware.Chip
