import DNF.Chip

/-! Shift and add, binary long division, and a fixed number of Euclidean
steps. For zero second argument a Euclidean step freezes the state and
connects the divisor input of the division circuit to one. -/
namespace DNF.Hardware.Chip
variable {n m k a b : ℕ}

abbrev Operands := Port.digits ×ₚ .digits

def multiply : ℕ → ℕ → Chip Operands .digits
  | 0,_ => lit 0
  | n+1,m =>
    let hi := fork (left ⋙ᶜ drop) right ⋙ᶜ multiply n m ⋙ᶜ shift
    let lo := fork (left ⋙ᶜ low) (fork right (lit 0)) ⋙ᶜ select m
    fork hi lo ⋙ᶜ add (n+1+m)

theorem widen (h : a < 2^n) (l : n ≤ m) : a < 2^m :=
  h.trans_le (Nat.pow_le_pow_right (by decide) l)

theorem run_multiply (ha : a < 2^n) (hb : b < 2^m) :
    (multiply n m).run (a,b) = a*b := by
  induction n generalizing a with
  | zero => simp only [pow_zero] at ha; simp [multiply,run,show a = 0 by omega]
  | succ n ih =>
    have u : 2*(a/2*b) < 2^(n+1+m) := by
      rw [show n+1+m = n+m+1 by omega,pow_succ',pow_add]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt (half a ha) hb) (by decide)
    simp only [multiply,run,ih (half a ha),run_select _ hb (Nat.two_pow_pos m),Port.Value]
    split
    · rename_i h
      rw [run_add u (widen hb (by omega))]
      simp only [decide_eq_true_eq] at h
      conv_rhs => rw [show a = 2*(a/2)+1 by omega]
      ring
    · rename_i h
      rw [run_add u (Nat.two_pow_pos _)]
      simp only [decide_eq_true_eq] at h
      conv_rhs => rw [show a = 2*(a/2) by omega]
      ring

def invert : Chip .pin .pin := gate (fun a _ _ => !a) pass pass pass

/-- Quotient so far, partial remainder, divisor. -/
def finish (m : ℕ) : Chip (.digits ×ₚ Operands) Operands :=
  let t := sub (m+1)
  fork (fork (right ⋙ᶜ t ⋙ᶜ right ⋙ᶜ invert) left ⋙ᶜ push)
    (right ⋙ᶜ fork (t ⋙ᶜ right) (fork left (t ⋙ᶜ left)) ⋙ᶜ select (m+1))

def divide : ℕ → ℕ → Chip Operands Operands
  | 0,_ => fork (lit 0) (lit 0)
  | n+1,m =>
    fork (fork (left ⋙ᶜ drop) right ⋙ᶜ divide n m) (fork (left ⋙ᶜ low) right) ⋙ᶜ
      fork (left ⋙ᶜ left)
        (fork (fork (right ⋙ᶜ left) (left ⋙ᶜ right) ⋙ᶜ push) (right ⋙ᶜ right)) ⋙ᶜ finish m

theorem run_finish {z q : ℕ} (hz : z < 2^(m+1)) (hb : b < 2^m) :
    (finish m).run (q,z,b) =
      (2*q + (if z < b then 0 else 1), if z < b then z else z-b) := by
  have l := run_sub hz (widen hb (Nat.le_succ _))
  simp only [finish,invert,run,run_gate,l,run_select _ hz ((Nat.sub_le _ b).trans_lt hz)]
  by_cases e : z < b <;> simp [e]

theorem run_divide (ha : a < 2^n) (hb : b < 2^m) (p : 0 < b) :
    (divide n m).run (a,b) = (a/b,a%b) := by
  induction n generalizing a with
  | zero => simp only [pow_zero] at ha; simp [divide,run,show a = 0 by omega]
  | succ n ih =>
    have l : Boolean.partialRem a b < 2^(m+1) := by
      unfold Boolean.partialRem
      rw [pow_succ]; have := Nat.mod_lt (a/2) p; omega
    simp only [divide,run,ih (half a ha),digit]
    change (finish m).run (a/2/b,Boolean.partialRem a b,b) = _
    rw [run_finish l hb]
    obtain ⟨e,f,g⟩ := Boolean.divide_step a b p
    exact Prod.ext (by dsimp; split <;> omega) g.symm

def step (n : ℕ) : Chip Operands Operands :=
  let z := right ⋙ᶜ isZero n
  let d := fork z (fork (lit 1) right) ⋙ᶜ select n
  fork (fork z pass ⋙ᶜ select n) (fork left d ⋙ᶜ divide n n ⋙ᶜ right)

theorem run_step (hn : 1 ≤ n) (ha : a < 2^n) (hb : b < 2^n) :
    (step n).run (a,b) = Boolean.step a b := by
  have o : 1 < 2^n := hn.trans_lt Nat.lt_two_pow_self
  have d : (if b = 0 then 1 else b) < 2^n := by split <;> omega
  have p : 0 < (if b = 0 then 1 else b) := by split <;> omega
  simp only [step,run,run_isZero hb,run_select _ ha hb,run_select _ o hb,decide_eq_true_eq,
    run_divide ha d p,Boolean.step]

def euclid (n : ℕ) : ℕ → Chip Operands .digits
  | 0 => left
  | k+1 => step n ⋙ᶜ step n ⋙ᶜ euclid n k

theorem step_small (ha : a < 2^n) (hb : b < 2^n) :
    (Boolean.step a b).1 < 2^n ∧ (Boolean.step a b).2 < 2^n := by
  by_cases h : b = 0
  · simp [h,Boolean.step,Nat.mod_one,ha]
  simp only [Boolean.step,if_neg h]
  exact ⟨hb,(Nat.mod_lt _ (by omega : 0 < b)).trans hb⟩

theorem run_euclid (hn : 1 ≤ n) (ha : a < 2^n) (hb : b < 2^n) (l : b < 2^k) :
    (euclid n k).run (a,b) = Nat.gcd a b := by
  induction k generalizing a b with
  | zero => simp only [pow_zero] at l; simp [euclid,run,show b = 0 by omega]
  | succ k ih =>
    obtain ⟨u,v⟩ := step_small ha hb
    obtain ⟨s,t⟩ := step_small u v
    have w : (Boolean.step (Boolean.step a b).1 (Boolean.step a b).2).2 < 2^k := by
      have := Boolean.step_half a b
      rw [pow_succ] at l; omega
    simp only [euclid,run]
    rw [run_step hn ha hb,run_step hn u v,ih s t w,Boolean.step_gcd,Boolean.step_gcd]

theorem size_multiply (n m : ℕ) : (multiply n m).size ≤ n*(100*(n+m+1))+1 := by
  induction n with
  | zero => simp [multiply,size]
  | succ n ih =>
    simp only [multiply,size]
    nlinarith [size_add (n+1+m),size_select m]

theorem size_divide (n m : ℕ) : (divide n m).size ≤ n*(400*(m+1))+3 := by
  induction n with
  | zero => simp [divide,size]
  | succ n ih =>
    simp only [divide,finish,invert,size,size_gate]
    nlinarith [size_sub (m+1),size_select (m+1)]

theorem size_step (n : ℕ) : (step n).size ≤ 512*(n+1)^2 := by
  simp only [step,size]
  nlinarith [size_isZero n,size_select n,size_divide n n]

theorem size_euclid (n k : ℕ) : (euclid n k).size ≤ k*(1100*(n+1)^2)+1 := by
  induction k with
  | zero => simp [euclid,size]
  | succ k ih =>
    simp only [euclid,size,Nat.succ_mul k]
    have := size_step n
    have : 1 ≤ (n+1)^2 := one_le_pow₀ (by omega)
    omega

end DNF.Hardware.Chip
