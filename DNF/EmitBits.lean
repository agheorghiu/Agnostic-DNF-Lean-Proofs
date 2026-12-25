import DNF.Emit

/-! Boolean operations, selection with the learner's tie rule, and the
arithmetic product for a parity. Enumeration is over the relevant array
of candidates or a local truth table. -/
namespace DNF.Emit
open Restriction Run
variable {I : Type} {n R a b : ℕ} {m : Memory}
  {e f : Code} {u v : ℚ} {x y : Bool}

def both := Code.gate .mul
def neg (p : Code) := Code.gate .sub (.num 1) p
def someBit [Numbered I] (t : I → Code) := neg (prod (fun i => neg (t i)))
def pick [Numbered I] (t w : I → Code) := sum fun i => Code.gate .mul (t i) (w i)
def choose [Numbered I] (v : I → Code) (i : I) :=
  prod fun j => Code.gate (if Numbered.code i ≤ Numbered.code j then .le else .lt) (v i) (v j)
def equal (x : Fin n → Code) (y : Word n) :=
  prod fun i => Code.gate .eq (x i) (flag (y i))
def table (F : Word n → Bool) (x : Fin n → Code) :=
  pick (equal x) (fun z => flag (F z))
def parity (s x : Fin n → Code) :=
  prod fun i => Code.mux (both (s i) (x i)) (unary .neg (.num 1)) (.num 1)

variable [hr : Fact (4 ≤ R)]

theorem Good.both (h : Good m R a e (bit x)) (k : Good m R b f (bit y)) :
    Good m R (max a b+1) (Emit.both e f) (bit (x && y)) :=
  (h.two .mul k).revalue (by cases x <;> cases y <;> norm_num [Arithmetic.Op.apply])

theorem Good.neg (h : Good m R a e (bit x)) :
    Good m R (max 1 a+1) (Emit.neg e) (bit (!x)) :=
  (Good.one.two .sub h).revalue (by cases x <;> norm_num [Arithmetic.Op.apply])

theorem Good.lt (h : Good m R a e v) (k : Good m R b f u) :
    Good m R (max a b+1) (.gate .lt e f) (bit (decide (v < u))) :=
  (h.two .lt k).revalue (by simp [bit,Arithmetic.Op.apply])

theorem Good.eq (h : Good m R a e v) (k : Good m R b f u) :
    Good m R (max a b+1) (.gate .eq e f) (bit (decide (v = u))) :=
  (h.two .eq k).revalue (by simp [bit,Arithmetic.Op.apply])

section
variable [Fintype I] [Numbered I] {t w : I → Code}

theorem Good.any (hc : Fintype.card I ≤ R) {p : I → Prop} [DecidablePred p]
    (h : ∀ i, Good m R a (t i) (bit (decide (p i)))) :
    Good m R (a+5) (someBit t) (bit (decide (∃ i, p i))) := by
  have k (i) := (h i).neg
  simp only [← decide_not] at k
  exact ((Good.all hc k).neg.up (by omega)).revalue (by simp [bit,← decide_not])

theorem Good.pick [DecidableEq I] (hc : Fintype.card I ≤ R) {j : I} {s : I → ℚ}
    (ht : ∀ i, Good m R a (t i) (bit (decide (j = i))))
    (hw : ∀ i, Good m R b (w i) (s i)) :
    Good m R (max a b+3) (Emit.pick t w) (s j) := by
  apply (Good.sum hc (fun i => (ht i).two .mul (hw i))).revalue
  simp [Arithmetic.Op.apply,bit,ite_mul]

theorem Good.choose [DecidableEq I] [Nonempty I] (hc : Fintype.card I ≤ R)
    {s : I → ℚ} (ht : ∀ i, Good m R a (t i) (s i)) (i : I) :
    Good m R (a+3) (Emit.choose t i) (bit (decide (minimum s = i))) := by
  have win : (minimum s = i) = (∀ j, earlier s i j) := by
    rw [minimum_eq,propext (best_iff _ _)]
    simp only [wins,earlier,rational,Rat.cast_le,Rat.cast_inj]
  refine (Good.all hc (p := earlier s i) (t := fun j => Code.gate
    (if Numbered.code i ≤ Numbered.code j then .le else .lt) (t i) (t j)) ?_).revalue
      (by simp [bit,win])
  intro j
  dsimp only
  split
  · rename_i h
    apply ((ht i).two .le (ht j)).up (by omega) |>.revalue
    simp [earlier,h,bit,Arithmetic.Op.apply]
  · rename_i h
    apply ((ht i).lt (ht j)).up (by omega) |>.revalue
    simp [earlier,h,lt_iff_le_and_ne]
end

theorem Bits.fixed (x : Word n) : Bits m R 1 (flag ∘ x) x := fun _ => Good.bool _

theorem Bits.equal {s : Fin n → Code} {z : Word n} (h : Bits m R a s z)
    (hn : n ≤ R) (y : Word n) :
    Good m R (a+4) (Emit.equal s y) (bit (decide (z = y))) := by
  refine (Good.all (by simpa using hn : Fintype.card (Fin n) ≤ R)
    (p := fun i => z i = y i) (t := fun i => Code.gate .eq (s i) (flag (y i))) ?_).revalue
      (by simp [bit,funext_iff])
  intro i
  apply ((h i).eq (.bool _)).up (by omega) |>.revalue
  have e (u v : Bool) : (bit u = bit v) = (u = v) := by cases u <;> cases v <;> norm_num
  simp only [e]

theorem Bits.table {s : Fin n → Code} {z : Word n} (h : Bits m R a s z)
    (hn : 2^n ≤ R) (F : Word n → Bool) :
    Good m R (a+7) (Emit.table F s) (bit (F z)) := by
  have p : Fintype.card (Word n) ≤ R := by simpa [Word,Fintype.card_fun] using hn
  exact (Good.pick p (s := bit ∘ F) (h.equal (Nat.lt_two_pow_self.le.trans hn))
    (fun _ => Good.bool _)).up (by omega)

theorem Bits.parity {s t : Fin n → Code} {z w : Word n}
    (h : Bits m R a s z) (k : Bits m R b t w) (hn : n ≤ R) :
    Good m R (max a b+5) (Emit.parity s t) (character z w) := by
  apply Good.prod (by simpa using hn)
  intro i
  exact (((h i).both (k i)).mux (Good.one.uni .neg) Good.one).up (by omega)

end DNF.Emit
