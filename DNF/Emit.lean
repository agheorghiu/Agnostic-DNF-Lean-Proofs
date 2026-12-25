import DNF.EmitHeight

/-! A concrete target for code generation after the replies arrive.
Registers have a bank and a natural address. A block evaluates its entries
in the *old* environment, and binds their results simultaneously for the
body. Blocks are the only sharing construct. The syntax contains neither
functions nor real constants. We charge even the addresses and integer
literals in unary. -/
namespace DNF.Emit
open Restriction Arithmetic

inductive Bank where
  | input | data | state | history
  deriving DecidableEq

inductive Code where
  | num (i : ℕ)
  | read (b : Bank) (i : ℕ)
  | gate (op : Op) (x y : Code)
  | mux (p x y : Code)
  | sum (row : List Code)
  | prod (row : List Code)
  | bind (b : Bank) (row : List Code) (body : Code)

abbrev Memory := Bank → ℕ → ℚ

def put (m : Memory) (b : Bank) (v : List ℚ) : Memory :=
  fun c => if c = b then fun i => v[i]?.getD 0 else m c

def Code.eval (m : Memory) : Code → ℚ
  | .num i => i
  | .read b i => m b i
  | .gate op x y => op.apply (eval m x) (eval m y)
  | .mux p x y => if eval m p = 1 then eval m x else eval m y
  | .sum row => (row.map (eval m)).sum
  | .prod row => (row.map (eval m)).prod
  | .bind b row body => eval (put m b (row.map (eval m))) body

def Code.size : Code → ℕ
  | .num i | .read _ i => i+1
  | .gate _ x y => size x + size y + 1
  | .mux p x y => size p + size x + size y + 1
  | .sum row | .prod row => (row.map size).sum + row.length + 1
  | .bind _ row body => (row.map size).sum + row.length + 1 + size body

variable {I : Type} {n R a b c d : ℕ} {m : Memory}
  {e f g : Code} {u v w : ℚ}

def bit (x : Bool) : ℚ := if x then 1 else 0
def flag (x : Bool) : Code := .num (if x then 1 else 0)
def unary (o : Op) (x : Code) : Code := .gate o x (.num 0)
def row [Numbered I] (t : I → Code) := List.ofFn (t ∘ Numbered.code.symm)
def sum [Numbered I] (t : I → Code) : Code := .sum (row t)
def prod [Numbered I] (t : I → Code) : Code := .prod (row t)
def load [Numbered I] (b : Bank) (i : I) := Code.read b (Numbered.code i).val

/-- At a sharing boundary, bound every stored scalar before it can be
copied. We certify both arms of a conditional, even the unused one. -/
inductive Shared (R : ℕ) : Memory → Code → Prop
  | num {m i} : Shared R m (.num i)
  | read {m b i} : Shared R m (.read b i)
  | gate {m o x y} : Shared R m x → Shared R m y → Shared R m (.gate o x y)
  | mux {m p x y} : Shared R m p → Shared R m x → Shared R m y → Shared R m (.mux p x y)
  | sum {m r} : (∀ e ∈ r, Shared R m e) → Shared R m (.sum r)
  | prod {m r} : (∀ e ∈ r, Shared R m e) → Shared R m (.prod r)
  | bind {m b r e} : (∀ f ∈ r, Shared R m f) →
      (∀ q : ℚ, q ∈ r.map (Code.eval m) → Fits (bankBits R) (q:ℝ)) →
      Shared R (put m b (r.map (Code.eval m))) e → Shared R m (.bind b r e)

structure Good (m : Memory) (R d : ℕ) (e : Code) (v : ℚ) : Prop where
  value : e.eval m = v
  size : e.size ≤ R^d
  shared : Shared R m e

def Bits (m : Memory) (R d : ℕ) (e : Fin n → Code) (v : Word n) :=
  ∀ i, Good m R d (e i) (bit (v i))

@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_one (x : Bool) : bit x = 1 ↔ x = true := by cases x <;> norm_num
@[simp] theorem bit_zero (x : Bool) : bit x = 0 ↔ x = false := by cases x <;> norm_num

theorem row_size [Numbered I] {t : I → Code} (h : ∀ i, (t i).size ≤ a) :
    ((row t).map Code.size).sum + (row t).length + 1 ≤ Numbered.size I*(a+1)+1 := by
  rw [row,List.length_ofFn,List.map_ofFn,List.sum_ofFn]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (Numbered.size I)) _ =>
    h ((Numbered.code (I := I)).symm i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at z
  simp only [Function.comp_apply,mul_add,mul_one]
  omega

def store [Numbered I] (m : Memory) (b : Bank) (v : I → ℚ) :=
  put m b (List.ofFn (v ∘ Numbered.code.symm))

theorem load_eval [Numbered I] (m : Memory) (b : Bank) (v : I → ℚ) (i : I) :
    (load b i).eval (store m b v) = v i := by
  simp [load,Code.eval,store,put,List.getElem?_eq_getElem]

theorem store_other [Numbered I] {b c : Bank} (h : c ≠ b) (m : Memory) (v : I → ℚ) :
    store m b v c = m c := by simp [store,put,h]

theorem row_eval [Numbered I] {t : I → Code} {v : I → ℚ} (h : ∀ i, (t i).eval m = v i) :
    (row t).map (Code.eval m) = List.ofFn (v ∘ Numbered.code.symm) := by
  rw [row,List.map_ofFn]; congr 1; funext; exact h _

theorem row_shared [Numbered I] {t : I → Code} (h : ∀ i, Shared R m (t i)) :
    ∀ e ∈ row t, Shared R m e := by
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact h _

theorem bind_shared [Numbered I] {t : I → Code} {s : I → ℚ} {bank : Bank}
    (h : ∀ i, (t i).eval m = s i) (a : ∀ i, Shared R m (t i))
    (v : ∀ i, Fits (bankBits R) (s i:ℝ)) (body : Shared R (store m bank s) e) :
    Shared R m (.bind bank (row t) e) := by
  refine .bind (row_shared a) ?_ ?_
  · rw [row_eval h]
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact v _
  · rw [row_eval h]
    exact body

namespace Good

theorem revalue (h : Good m R a e v) (hv : v = u) : Good m R a e u := hv ▸ h

variable [hr : Fact (4 ≤ R)]

theorem up (h : Good m R a e v) (l : a ≤ b) : Good m R b e v :=
  ⟨h.1,h.2.trans (Nat.pow_le_pow_right (by have := hr.out; omega) l),h.3⟩

theorem num {i : ℕ} (h : i ≤ R) : Good m R 2 (.num i) i := by
  refine ⟨by rw [Code.eval],?_,.num⟩
  rw [Code.size]; nlinarith [hr.out]

omit hr in
theorem zero : Good m R 0 (.num 0) 0 := ⟨by simp [Code.eval],by simp [Code.size],.num⟩
theorem one : Good m R 1 (.num 1) 1 := by
  refine ⟨by simp [Code.eval],?_,.num⟩
  simpa [Code.size] using (show 2 ≤ R by have := hr.out; omega)

theorem bool (x : Bool) : Good m R 1 (flag x) (bit x) := by
  cases x
  · exact zero.up (by decide)
  · exact one

theorem two (h : Good m R a e v) (o : Op) (k : Good m R b f u) :
    Good m R (max a b+1) (.gate o e f) (o.apply v u) := by
  refine ⟨by rw [Code.eval,h.1,k.1],?_,.gate h.3 k.3⟩
  rw [Code.size]
  exact (Nat.succ_le_succ (Nat.add_le_add (h.up (le_max_left a b)).2
    (k.up (le_max_right a b)).2)).trans (by rw [← two_mul]; exact Small.cap _ _)

theorem uni (h : Good m R a e v) (o : Op) :
    Good m R (a+1) (unary o e) (o.apply v 0) := (h.two o zero).up (by omega)

theorem mux {p : Bool} (l : Good m R a e (bit p)) (h : Good m R b f u)
    (k : Good m R c g w) :
    Good m R (max (max a b) c + 1) (.mux e f g) (if p then u else w) := by
  refine ⟨by simp only [Code.eval,l.1,h.1,k.1,bit_one],?_,.mux l.3 h.3 k.3⟩
  let D := max (max a b) c
  have x := (l.up (show a ≤ D by unfold D; omega)).2
  have y := (h.up (show b ≤ D by unfold D; omega)).2
  have z := (k.up (show c ≤ D by unfold D; omega)).2
  have le := Nat.mul_le_mul_left (R^D) hr.out
  have pos : 1 ≤ R^D := one_le_pow₀ (by have := hr.out; omega)
  rw [Code.size,pow_succ]
  change _ ≤ R^D * R
  omega

section
variable [Numbered I] {t : I → Code} {s : I → ℚ}

theorem loaded (b : Bank) (s : I → ℚ) (h : Numbered.size I ≤ R+1) (i : I) :
    Good (store m b s) R 2 (load b i) (s i) := by
  refine ⟨load_eval ..,?_,.read⟩
  rw [load,Code.size]
  exact (Nat.succ_le_of_lt (Numbered.code i).isLt).trans
    (h.trans (show R+1 ≤ R^2 by nlinarith [hr.out]))

theorem array (h : ∀ i, Good m R a (t i) (s i)) (hc : Numbered.size I ≤ R) :
    ((row t).map Code.size).sum + (row t).length + 1 ≤ R^(a+2) :=
  (row_size (fun i => (h i).2)).trans (Small.vec hc)

variable [Fintype I]

theorem sum (hc : Fintype.card I ≤ R) (h : ∀ i, Good m R a (t i) (s i)) :
    Good m R (a+2) (Emit.sum t) (∑ i, s i) := by
  refine ⟨?_,by rw [Emit.sum,Code.size]; exact array h ((Numbered.count _).le.trans hc),
    .sum (row_shared fun i => (h i).3)⟩
  rw [Emit.sum,Code.eval,row_eval (fun i => (h i).1),List.sum_ofFn]
  exact Fintype.sum_equiv Numbered.code.symm _ _ (fun _ => rfl)

theorem prod (hc : Fintype.card I ≤ R) (h : ∀ i, Good m R a (t i) (s i)) :
    Good m R (a+2) (Emit.prod t) (∏ i, s i) := by
  refine ⟨?_,by rw [Emit.prod,Code.size]; exact array h ((Numbered.count _).le.trans hc),
    .prod (row_shared fun i => (h i).3)⟩
  rw [Emit.prod,Code.eval,row_eval (fun i => (h i).1),List.prod_ofFn]
  exact Fintype.prod_equiv Numbered.code.symm _ _ (fun _ => rfl)

theorem all (hc : Fintype.card I ≤ R) {p : I → Prop} [DecidablePred p]
    (h : ∀ i, Good m R a (t i) (bit (decide (p i)))) :
    Good m R (a+2) (Emit.prod t) (bit (decide (∀ i, p i))) := by
  apply (prod hc h).revalue
  by_cases he : ∀ i, p i
  · simp [he]
  rw [decide_eq_false he,bit_false]
  push_neg at he
  obtain ⟨i,hi⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end
end Good

end DNF.Emit
