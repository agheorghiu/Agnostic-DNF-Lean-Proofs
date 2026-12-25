import DNF.Divide
import DNF.Registers

/-! Reduced fractions. Store the positive and negative parts of the numerator
separately, along with the strictly positive denominator. Reduction after
each arithmetic operation permits reusing the register height bound. -/
noncomputable section
namespace DNF.Boolean
variable {X : Type} {S T : Wires X} {n m a : ℕ} {u v d : Num X} {q r : X → ℚ}

def plus (x : ℚ) := x.num.toNat
def minus (x : ℚ) := (-x.num).toNat

theorem fraction (x : ℚ) : ((plus x:ℚ)-minus x)/x.den = x := by
  have e : (plus x:ℤ)-minus x = x.num := by unfold plus minus; omega
  rw [show (plus x:ℚ)-minus x = x.num by exact_mod_cast e, Rat.num_div_den]

structure Holds (S : Wires X) (n : ℕ) (q : X → ℚ) : Prop where
  p : Has S n (fun x => plus (q x))
  m : Has S n (fun x => minus (q x))
  d : Has S n (fun x => (q x).den)

theorem Holds.more (h : Holds S n q) (s : Steps S T a) : Holds T n q :=
  ⟨h.p.more s,h.m.more s,h.d.more s⟩

theorem Holds.resize (h : Holds S n q) (k : ∀ x, Arithmetic.Sized m (q x)) :
    Holds S (m+1) q := by
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)
  refine ⟨h.p.size ?_,h.m.size ?_,h.d.size fun x => (k x).2.trans_lt lt⟩
  all_goals
    intro x
    have b := (k x).1
    dsimp only [plus,minus]
    omega

theorem Holds.const (S : Wires X) {c : ℚ} (h : Arithmetic.Sized m c) :
    Holds S (m+1) (fun _ => c) := by
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)
  have b := h.1
  exact ⟨Has.const _ (by unfold plus; omega), Has.const _ (by unfold minus; omega),
    Has.const _ (h.2.trans_lt lt)⟩

theorem Holds.neg (h : Holds S n q) : Holds S n (fun x => -q x) := by
  constructor
  · simpa only [plus,minus,Rat.num_neg_eq_neg_num] using h.m
  · simpa only [plus,minus,Rat.num_neg_eq_neg_num,neg_neg] using h.p
  · simpa only [Rat.den_neg_eq_den] using h.d

theorem choose {p : X → Prop} [∀ x, Decidable (p x)] (hp : Bit S p)
    (h : Holds S n q) (k : Holds S n r) :
    Makes S (3*n) (fun T => Holds T n (fun x => if p x then q x else r x)) := by
  obtain ⟨_,s,i⟩ := muxD hp h.p k.p
  obtain ⟨_,t,j⟩ := muxD (hp.more s) (h.m.more s) (k.m.more s)
  obtain ⟨_,l,b⟩ := muxD (hp.more (s.seq t)) (h.d.more (s.seq t)) (k.d.more (s.seq t))
  refine ⟨_,((s.seq t).seq l).pad (by omega),?_⟩
  constructor
  · simpa only [apply_ite plus] using i.more (t.seq l)
  · simpa only [apply_ite minus] using j.more l
  · simpa only [apply_ite Rat.den] using b

def divisor (u v d : ℕ) := Nat.gcd ((u-v)+(v-u)) d

theorem reduce_eq {u v d : ℕ} {q : ℚ} (hd : 0 < d) (e : q = ((u:ℚ)-v)/d) :
    (u-v)/divisor u v d = plus q ∧ (v-u)/divisor u v d = minus q ∧
      d/divisor u v d = q.den := by
  have h : q = Rat.divInt ((u:ℤ)-v) d := by simpa [Rat.divInt_eq_div] using e
  obtain ⟨c,hc,hq⟩ := Rat.num_den_mk (by exact_mod_cast hd.ne') h
  have pc : 0 < c := pos_of_mul_pos_left (by rw [← hq]; exact_mod_cast hd) (by positivity)
  let t := c.natAbs
  have pt : 0 < t := by unfold t; omega
  have ht : (t:ℤ) = c := by unfold t; omega
  have de : d = t*q.den := by exact_mod_cast (show (d:ℤ) = t*(q.den:ℤ) by rw [ht,hq])
  have mag : (u-v)+(v-u) = t*q.num.natAbs := by
    rw [show u-v+(v-u) = ((u:ℤ)-v).natAbs by omega, hc, Int.natAbs_mul]
  have g : divisor u v d = t := by
    rw [divisor,mag,de,Nat.gcd_mul_left,q.reduced.gcd_eq_one,mul_one]
  have p : u-v = t*plus q := by
    by_cases b : 0 ≤ q.num
    · have z := mul_nonneg pc.le b
      have eq : ((u-v:ℕ):ℤ) = t*(plus q:ℤ) := by
        rw [ht,plus,Int.toNat_of_nonneg b]; omega
      exact_mod_cast eq
    · have z := mul_nonpos_of_nonneg_of_nonpos pc.le (le_of_not_ge b)
      rw [show plus q = 0 by unfold plus; omega,mul_zero]; omega
  have m : v-u = t*minus q := by
    by_cases b : q.num ≤ 0
    · have z := mul_nonpos_of_nonneg_of_nonpos pc.le b
      have eq : ((v-u:ℕ):ℤ) = t*(minus q:ℤ) := by
        rw [ht,minus,Int.toNat_of_nonneg (by omega),mul_neg]; omega
      exact_mod_cast eq
    · have z := mul_nonneg pc.le (le_of_not_ge b)
      rw [show minus q = 0 by unfold minus; omega,mul_zero]; omega
  rw [g,p,m,de,Nat.mul_div_cancel_left _ pt,Nat.mul_div_cancel_left _ pt,
    Nat.mul_div_cancel_left _ pt]
  exact ⟨rfl,rfl,rfl⟩

def reduceCost (n : ℕ) := 10*n + n*(2*stepCost n) + 3*(n*(5*(n+1)+1))

theorem reduce (hn : 1 ≤ n) (h : Has S n u) (k : Has S n v) (l : Has S n d)
    (pos : ∀ x, 0 < d x) (e : ∀ x, q x = ((u x:ℚ)-v x)/d x) :
    Makes S (reduceCost n) (fun T => Holds T n q) := by
  obtain ⟨_,s,i,_⟩ := sub h k
  obtain ⟨_,t,j,_⟩ := sub (k.more s) (h.more s)
  obtain ⟨_,a,b⟩ := add (i.more t) j
  have lim : ∀ x, u x - v x + (v x - u x) < 2^n := by
    intro x; have := h.bound x; have := k.bound x; omega
  have dl := l.more ((s.seq t).seq a)
  obtain ⟨_,c,g⟩ := gcd_steps hn (b.size lim) dl dl.bound
  have hp (x) : 0 < divisor (u x) (v x) (d x) := Nat.gcd_pos_of_pos_right _ (pos x)
  obtain ⟨_,f,w,_⟩ := divide (i.more ((t.seq a).seq c)) g hp
  obtain ⟨_,r,y,_⟩ := divide (j.more ((a.seq c).seq f)) (g.more f) hp
  obtain ⟨_,z,o,_⟩ := divide (dl.more ((c.seq f).seq r)) (g.more (f.seq r)) hp
  have eq (x) := reduce_eq (pos x) (e x)
  refine ⟨_,((((((s.seq t).seq a).seq c).seq f).seq r).seq z).pad
    (by unfold reduceCost; omega),?_⟩
  constructor
  · rw [← funext fun x => (eq x).1]; exact w.more (r.seq z)
  · rw [← funext fun x => (eq x).2.1]; exact y.more z
  · rw [← funext fun x => (eq x).2.2]; exact o

end DNF.Boolean
