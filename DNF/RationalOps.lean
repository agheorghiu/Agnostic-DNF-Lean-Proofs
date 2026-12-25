import DNF.Fraction

/-! Boolean gate counts for arithmetic with reduced fractions. -/
noncomputable section
namespace DNF.Boolean
variable {X : Type} {S T : Wires X} {n a : ℕ} {q r : X → ℚ}

theorem inv_fields (q : ℚ) :
    plus q⁻¹ = (if plus q = 0 then 0 else q.den) ∧
    minus q⁻¹ = (if minus q = 0 then 0 else q.den) ∧
    (q⁻¹).den = (if plus q + minus q = 0 then 1 else plus q + minus q) := by
  have g : Int.gcd (q.den:ℤ) q.num = 1 := by
    simp only [Int.gcd,Int.natAbs_natCast,Nat.gcd_comm q.den,q.reduced.gcd_eq_one]
  rcases lt_trichotomy q.num 0 with h|h|h
  · simp only [plus,minus,Rat.inv_def',Rat.num_mk,Rat.den_mk,g,
      Int.sign_eq_neg_one_of_neg h,Int.natCast_one,Int.ediv_one,Nat.div_one,neg_one_mul]
    split_ifs <;> omega
  · rw [Rat.num_eq_zero.mp h]; norm_num [plus,minus]
  · simp only [plus,minus,Rat.inv_def',Rat.num_mk,Rat.den_mk,g,
      Int.sign_eq_one_of_pos h,Int.natCast_one,Int.ediv_one,Nat.div_one,one_mul]
    split_ifs <;> omega

theorem Holds.inv (hn : 1 ≤ n) (h : Holds S n q) :
    Makes S (20*n+7) (fun T => Holds T n (fun x => (q x)⁻¹)) := by
  obtain ⟨_,s,i⟩ := isZero h.p
  obtain ⟨_,t,j⟩ := isZero (h.m.more s)
  obtain ⟨_,a,z⟩ := add (h.p.more (s.seq t)) (h.m.more (s.seq t))
  obtain ⟨_,b,k⟩ := isZero z
  have lim (x) : plus (q x) + minus (q x) < 2^n := by
    have p := h.p.bound x; have m := h.m.bound x
    simp only [plus,minus] at *; omega
  have dl := h.d.more (((s.seq t).seq a).seq b)
  obtain ⟨_,c,p⟩ := muxD (i.more ((t.seq a).seq b)) (Has.zero _ _) dl
  obtain ⟨_,d,m⟩ := muxD (j.more ((a.seq b).seq c)) (Has.zero _ _) (dl.more c)
  obtain ⟨_,e,w⟩ := muxD (k.more (c.seq d))
    (Has.const _ (hn.trans_lt Nat.lt_two_pow_self)) ((z.size lim).more ((b.seq c).seq d))
  refine ⟨_,((((((s.seq t).seq a).seq b).seq c).seq d).seq e).pad (by omega),?_⟩
  constructor
  · simp only [fun x => (inv_fields (q x)).1]; exact p.more (d.seq e)
  · simp only [fun x => (inv_fields (q x)).2.1]; exact m.more e
  · simp only [fun x => (inv_fields (q x)).2.2]; exact w

def calcCost (n : ℕ) := 5*(3*n*(n+n)) + 4*(n+n) + reduceCost (n+n+1)

theorem products {a b c d e f g j k l : Num X}
    (ha : Has S n a) (hb : Has S n b) (hc : Has S n c) (hd : Has S n d)
    (he : Has S n e) (hf : Has S n f) (hg : Has S n g) (hj : Has S n j)
    (hk : Has S n k) (hl : Has S n l) (pos : ∀ x, 0 < k x*l x)
    (eq : ∀ x, q x = (((a x*b x+c x*d x:ℕ):ℚ)-(e x*f x+g x*j x:ℕ))/(k x*l x:ℕ)) :
    Makes S (calcCost n) (fun T => Holds T (n+n+1) q) := by
  obtain ⟨_,s,v⟩ := mul ha hb
  obtain ⟨_,t,w⟩ := mul (hc.more s) (hd.more s)
  obtain ⟨_,u,p⟩ := add (v.more t) w
  have i := (s.seq t).seq u
  obtain ⟨_,r,y⟩ := mul (he.more i) (hf.more i)
  obtain ⟨_,m,z⟩ := mul (hg.more (i.seq r)) (hj.more (i.seq r))
  obtain ⟨_,o,b⟩ := add (y.more m) z
  have ii := (r.seq m).seq o
  obtain ⟨_,h,l⟩ := mul (hk.more (i.seq ii)) (hl.more (i.seq ii))
  obtain ⟨_,f,a⟩ := reduce (show 1 ≤ n+n+1 by omega) (p.more (ii.seq h)) (b.more h)
    (l.up (Nat.le_succ _)) pos eq
  exact ⟨_,(((i.seq ii).seq h).seq f).pad (by unfold calcCost; omega),a⟩

theorem Holds.add (h : Holds S n q) (k : Holds S n r) :
    Makes S (calcCost n) (fun T => Holds T (n+n+1) (fun x => q x + r x)) := by
  refine products h.p k.d k.p h.d h.m k.d k.m h.d h.d k.d
    (fun x => Nat.mul_pos (q x).den_pos (r x).den_pos) ?_
  intro x
  have i : ((q x).den:ℚ) ≠ 0 := by exact_mod_cast (q x).den_nz
  have j : ((r x).den:ℚ) ≠ 0 := by exact_mod_cast (r x).den_nz
  conv_lhs => rw [← fraction (q x),← fraction (r x)]
  push_cast; field_simp; ring

theorem Holds.mul (h : Holds S n q) (k : Holds S n r) :
    Makes S (calcCost n) (fun T => Holds T (n+n+1) (fun x => q x * r x)) := by
  refine products h.p k.p h.m k.m h.p k.m h.m k.p h.d k.d
    (fun x => Nat.mul_pos (q x).den_pos (r x).den_pos) ?_
  intro x
  conv_lhs => rw [← fraction (q x),← fraction (r x)]
  push_cast; rw [div_mul_div_comm]; ring

theorem Holds.nonneg (h : Holds S n q) :
    Makes S (4*n+1) (fun T => Bit T (fun x => 0 ≤ q x)) := by
  have e : (fun x => minus (q x) = 0) = fun x => 0 ≤ q x := by
    funext x; apply propext; rw [← Rat.num_nonneg]; unfold minus; omega
  rw [← e]
  exact isZero h.m

def compareCost (n : ℕ) := calcCost n + 2*(4*(n+n+1)+1)

theorem Holds.compare (h : Holds S n q) (k : Holds S n r) :
    Makes S (compareCost n) (fun T => Bit T (fun x => q x ≤ r x) ∧
      Bit T (fun x => r x ≤ q x)) := by
  obtain ⟨_,s,i⟩ := k.add h.neg
  obtain ⟨_,t,l⟩ := i.nonneg
  obtain ⟨_,a,b⟩ := (i.neg.more t).nonneg
  refine ⟨_,((s.seq t).seq a).pad (by unfold compareCost; omega),?_,?_⟩
  · simpa only [← sub_eq_add_neg,sub_nonneg] using l.more a
  · simpa only [← sub_eq_add_neg,neg_sub,sub_nonneg] using b

end DNF.Boolean
