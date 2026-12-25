import DNF.Adder

/-! Binary long division and Euclid's algorithm. After two Euclidean
steps the smaller argument has lost at least one bit. -/
noncomputable section
namespace DNF.Boolean
variable {X : Type} {S : Wires X} {n m : ℕ} {u v : Num X}

theorem muxD {p : X → Prop} [∀ x, Decidable (p x)] (hp : Bit S p)
    (h : Has S n u) (k : Has S n v) :
    Makes S n (fun T => Has T n (fun x => if p x then u x else v x)) := by
  convert mux hp h k using 3
  funext x
  by_cases e : p x <;> simp [e]

def partialRem (x y : ℕ) := 2 * (x / 2 % y) + x % 2

theorem divide_step (x y : ℕ) (h : 0 < y) :
    x / y / 2 = x / 2 / y ∧
    (x / y % 2 = 1 ↔ ¬ partialRem x y < y) ∧
    x % y = if partialRem x y < y then partialRem x y else partialRem x y - y := by
  have eq : x / y / 2 = x / 2 / y := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm y]
  have dec : x = y * (2*(x/2/y)) + partialRem x y := by
    unfold partialRem
    linarith [Nat.div_add_mod (x/2) y,Nat.div_add_mod x 2]
  have rem : x % y < y := Nat.mod_lt _ h
  have small : partialRem x y < 2*y := by
    unfold partialRem; have := Nat.mod_lt (x/2) h; omega
  refine ⟨eq,?_⟩
  rcases Nat.mod_two_eq_zero_or_one (x/y) with a|a
  · have d : x/y = 2*(x/2/y) := by omega
    have e := Nat.div_add_mod x y
    rw [d] at e
    have k : x % y = partialRem x y := by omega
    rw [← k]; simp [rem,a]
  · have d : x/y = 2*(x/2/y)+1 := by omega
    have e := Nat.div_add_mod x y
    rw [d,mul_add,mul_one] at e
    have k : ¬ partialRem x y < y := by omega
    simp only [a,k,if_false,not_false_eq_true,true_iff,true_and]
    omega

theorem divide (h : Has S n u) (k : Has S m v) (pos : ∀ x, 0 < v x) :
    Makes S (n*(5*(m+1)+1)) (fun T => Has T n (fun x => u x/v x) ∧
      Has T m (fun x => u x%v x)) := by
  induction n generalizing u with
  | zero =>
    rw [h.empty]
    simp only [Nat.zero_div,Nat.zero_mod,zero_mul]
    exact ⟨_,.nil,Has.zero _ _,Has.zero _ _⟩
  | succ n ih =>
    obtain ⟨T,s,q,r⟩ := ih h.tail
    let z : Num X := fun x => partialRem (u x) (v x)
    have hz : Has T (m+1) z := by
      refine pack (u := fun x => half u x % v x) ?_ ?_ r
      · intro x; dsimp only [z,half,partialRem]; omega
      · convert h.first.more s using 1
        funext x; unfold low z partialRem; apply propext; omega
    obtain ⟨U,t,d,lt⟩ := sub hz ((k.more s).up (Nat.le_succ m))
    obtain ⟨V,f,b⟩ := gate (f := low (fun x => u x/v x)) lt lt lt (by
      intro x y e _ _
      exact (divide_step _ _ (pos x)).2.1.trans
        ((not_congr e).trans (divide_step _ _ (pos y)).2.1.symm))
    obtain ⟨W,g,j⟩ := muxD (lt.more f) (hz.more (t.seq f)) (d.more f)
    refine ⟨_,(((s.seq t).seq f).seq g).pad (by nlinarith),?_,?_⟩
    · exact pack (fun x => (divide_step _ _ (pos x)).1) (b.more g) (q.more ((t.seq f).seq g))
    · have e := funext fun x => (divide_step (u x) _ (pos x)).2.2
      rw [e]
      refine j.size ?_
      intro x
      dsimp only [z]
      rw [← (divide_step (u x) _ (pos x)).2.2]
      exact (Nat.mod_lt _ (pos x)).trans (k.bound x)

def step (a b : ℕ) := (if b = 0 then a else b, a % (if b = 0 then 1 else b))

theorem step_gcd (a b : ℕ) : Nat.gcd (step a b).1 (step a b).2 = Nat.gcd a b := by
  by_cases h : b = 0
  · simp [step,h,Nat.mod_one]
  simp only [step,if_neg h]
  rw [Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm]

theorem step_half (a b : ℕ) : 2*(step (step a b).1 (step a b).2).2 ≤ b := by
  by_cases z : b = 0
  · simp [z,step,Nat.mod_one]
  have p : a%b < b := Nat.mod_lt _ (by omega)
  simp only [step,if_neg z]
  by_cases k : a%b = 0
  · simp [k,Nat.mod_one]
  rw [if_neg k]
  by_cases le : 2*(a%b) ≤ b
  · have := Nat.mod_lt b (show 0 < a%b by omega); omega
  · rw [Nat.mod_eq_sub_mod p.le,Nat.mod_eq_of_lt (by omega)]; omega

def stepCost (n : ℕ) := 4*n+1+n+n+n*(5*(n+1)+1)

theorem euclid (hn : 1 ≤ n) (h : Has S n u) (k : Has S n v) :
    Makes S (stepCost n) (fun T => Has T n (fun x => (step (u x) (v x)).1) ∧
      Has T n (fun x => (step (u x) (v x)).2)) := by
  obtain ⟨T,s,z⟩ := isZero k
  obtain ⟨U,t,w⟩ := muxD z (h.more s) (k.more s)
  have one := Has.const U (show 1 < 2^n from hn.trans_lt Nat.lt_two_pow_self)
  obtain ⟨V,f,d⟩ := muxD (z.more t) one (k.more (s.seq t))
  obtain ⟨W,g,_,r⟩ := divide (h.more ((s.seq t).seq f)) d (fun x => by split <;> omega)
  exact ⟨_,((s.seq t).seq f).seq g,w.more (f.seq g),r⟩

theorem gcd_steps (hn : 1 ≤ n) (h : Has S n u) (k : Has S n v) (le : ∀ x, v x < 2^m) :
    Makes S (m*(2*stepCost n)) (fun T => Has T n (fun x => Nat.gcd (u x) (v x))) := by
  induction m generalizing S u v with
  | zero =>
    have e : v = fun _ => 0 := funext fun x => by simpa using le x
    rw [e]; simp only [Nat.gcd_zero_right,zero_mul]; exact ⟨_,.nil,h⟩
  | succ m ih =>
    obtain ⟨T,s,a,b⟩ := euclid hn h k
    obtain ⟨U,t,c,d⟩ := euclid hn a b
    obtain ⟨V,f,g⟩ := ih c d (fun x => by
      have := step_half (u x) (v x); specialize le x; rw [pow_succ] at le; omega)
    simp only [step_gcd] at g
    exact ⟨_,((s.seq t).seq f).pad (by nlinarith),g⟩

end DNF.Boolean
