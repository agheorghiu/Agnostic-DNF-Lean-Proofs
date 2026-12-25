import DNF.Height

/-! A straight-line arithmetic circuit model. `Build R S f c` constructs
the wire `f` from the available wires `S`, at cost at most `c`. A `store`
node binds an array of computed wires, so its body can reuse them for
free. Sums and products are charged for all their scalar operations.
The base `R` in `Small` bounds array lengths; the constants and shared
values need at most `16*R+1` magnitude bits per numerator and denominator. -/
noncomputable section
open Finset
namespace DNF.Arithmetic
variable {X I : Type} {S U : Set (X → ℝ)} {R a b c d : ℕ} {f g : X → ℝ}

inductive Binary : (ℝ → ℝ → ℝ) → Prop
  | add : Binary (· + ·)
  | sub : Binary (· - ·)
  | mul : Binary (· * ·)
  | div : Binary (· / ·)
  | lt : Binary (fun x y => event (x < y))
  | le : Binary (fun x y => event (x ≤ y))
  | eq : Binary (fun x y => event (x = y))

inductive Unary : (ℝ → ℝ) → Prop
  | clip : Unary DNF.clip
  | sign : Unary sgn
  | abs : Unary abs
  | neg : Unary Neg.neg

inductive Build (R : ℕ) : Set (X → ℝ) → (X → ℝ) → ℕ → Prop
  | input {S : Set (X → ℝ)} {f} (h : f ∈ S) : Build R S f 0
  | const {S} (u : ℝ) (hu : Compact R u) : Build R S (fun _ => u) 1
  | pad {S f a b} (h : Build R S f a) (e : a ≤ b) : Build R S f b
  | unary {S f a op} (o : Unary op) (h : Build R S f a) : Build R S (fun x => op (f x)) (a+1)
  | binary {S f g a b op} (o : Binary op) (h : Build R S f a) (k : Build R S g b) :
      Build R S (fun x => op (f x) (g x)) (a+b+1)
  | sum {I : Type} [Fintype I] {S a} {u : I → X → ℝ} (h : ∀ i, Build R S (u i) a) :
      Build R S (fun x => ∑ i, u i x) (Fintype.card I*(a+1)+1)
  | prod {I : Type} [Fintype I] {S a} {u : I → X → ℝ} (h : ∀ i, Build R S (u i) a) :
      Build R S (fun x => ∏ i, u i x) (Fintype.card I*(a+1)+1)
  | store {I : Type} [Fintype I] {S f a b} (u : I → X → ℝ) (h : ∀ i, Build R S (u i) a)
      (prec : ∀ i x, Compact R (u i x))
      (k : Build R (S ∪ Set.range u) f b) : Build R S f (Fintype.card I*a+b)

theorem Build.weaken (h : Build R S f a) (e : S ⊆ U) : Build R U f a := by
  induction h generalizing U with
  | input h => exact .input (e h)
  | const u hu => exact .const u hu
  | pad _ t ih => exact (ih e).pad t
  | unary o _ ih => exact .unary o (ih e)
  | binary o _ _ ih ik => exact .binary o (ih e) (ik e)
  | sum _ ih => exact .sum fun i => ih i e
  | prod _ ih => exact .prod fun i => ih i e
  | store u _ prec _ ih ik =>
    exact .store u (fun i => ih i e) prec (ik (Set.union_subset_union e (Set.Subset.refl _)))

def Small (S : Set (X → ℝ)) (R d : ℕ) (f : X → ℝ) := Build R S f (R^d)

namespace Small

theorem rewire (h : Small S R a f) (e : ∀ x, f x = g x) : Small S R a g :=
  funext e ▸ h
theorem weaken (h : Small S R a f) (e : S ⊆ U) : Small U R a f :=
  Build.weaken h e
theorem source (h : f ∈ S) : Small S R 0 f := (Build.input h).pad (Nat.zero_le _)
theorem lit (u : ℝ) (h : Compact R u) : Small S R 0 (fun _ => u) := Build.const _ h

variable [hr : Fact (4 ≤ R)]

theorem up (h : Small S R a f) (e : a ≤ b) : Small S R b f :=
  Build.pad h (Nat.pow_le_pow_right (by have := hr.out; omega) e)

theorem cap (R d : ℕ) [h : Fact (4 ≤ R)] : 2*R^d+1 ≤ R^(d+1) := by
  have z := h.out
  have p : 1 ≤ R^d := one_le_pow₀ (by omega)
  rw [pow_succ]; nlinarith

theorem one {op} (h : Small S R a f) (o : Unary op) : Small S R (a+1) (fun x => op (f x)) :=
  (Build.unary o h).pad ((by omega : R^a+1 ≤ 2*R^a+1).trans (cap _ _))

theorem two {op} (h : Small S R a f) (o : Binary op) (k : Small S R b g) :
    Small S R (max a b+1) (fun x => op (f x) (g x)) :=
  (Build.binary o (h.up (le_max_left a b)) (k.up (le_max_right a b))).pad
    (by rw [← two_mul]; exact cap _ _)

theorem vec (h : c ≤ R) : c*(R^a+1)+1 ≤ R^(a+2) := by
  have r := hr.out
  have z : 1 ≤ R^a := one_le_pow₀ (by omega)
  have t := Nat.mul_le_mul h (show R^a+1 ≤ 2*R^a by omega)
  exact le_trans (Nat.add_le_add_right t 1) (by
    rw [mul_left_comm,← pow_succ']; exact cap R _)

theorem sum [Fintype I] (h : Fintype.card I ≤ R) {u : I → X → ℝ}
    (p : ∀ i, Small S R a (u i)) : Small S R (a+2) (fun x => ∑ i, u i x) :=
  (Build.sum p).pad (vec h)

theorem prod [Fintype I] (h : Fintype.card I ≤ R) {u : I → X → ℝ}
    (p : ∀ i, Small S R a (u i)) : Small S R (a+2) (fun x => ∏ i, u i x) :=
  (Build.prod p).pad (vec h)

theorem all [Fintype I] (h : Fintype.card I ≤ R) {u : X → I → Prop}
    (p : ∀ i, Small S R a (fun x => event (u x i))) :
    Small S R (a+2) (fun x => event (∀ i, u x i)) :=
  (prod h p).rewire (fun x => prod_event (u x))

theorem compl {p : X → Prop} (h : Small S R a (fun x => event (p x))) :
    Small S R (a+1) (fun x => event (¬p x)) := by
  apply (((lit 1 Fits.one).two .sub h).up (by omega)).rewire
  intro x
  by_cases hx : p x <;> simp [hx]

theorem any [Fintype I] (h : Fintype.card I ≤ R) {u : X → I → Prop}
    (p : ∀ i, Small S R a (fun x => event (u x i))) :
    Small S R (a+4) (fun x => event (∃ i, u x i)) := by
  apply (all h (u := fun x i => ¬u x i) (fun i => (p i).compl)).compl.rewire
  simp

theorem both {p q : X → Prop} (h : Small S R a (fun x => event (p x)))
    (k : Small S R b (fun x => event (q x))) :
    Small S R (max a b+1) (fun x => event (p x ∧ q x)) := by
  apply (h.two .mul k).rewire
  intro x
  by_cases hx : p x <;> simp [hx]

theorem mux {p : X → Prop} [DecidablePred p] (t : Small S R c (fun x => event (p x)))
    (h : Small S R a f) (k : Small S R b g) :
    Small S R (max (max c a) b+4) (fun x => if p x then f x else g x) := by
  refine (((t.two .mul h).two .add (t.compl.two .mul k)).up (by omega)).rewire ?_
  intro x; by_cases e : p x <;> simp [e]

theorem choose [Fintype I] [Numbered I] [Nonempty I] (h : Fintype.card I ≤ R) {v : X → I → ℝ}
    (hv : ∀ i, Small S R a (fun x => v x i)) (i : I) :
    Small S R (a+7) (fun x => event (best (v x) = i)) := by
  simp only [best_iff,wins]
  apply all h
  intro j
  have k := (hv i).two .le (hv j)
  have t := (hv i).two .eq (hv j)
  by_cases e : Numbered.code i ≤ Numbered.code j
  · simpa only [e,implies_true,and_true] using k.up (show max a a+1 ≤ a+5 by omega)
  · simp only [e,imp_false]
    exact (k.both t.compl).up (by omega)

theorem select [Fintype I] (h : Fintype.card I ≤ R) {idx : X → I} {u : X → I → ℝ}
    (t : ∀ i, Small S R a (fun x => event (idx x = i)))
    (p : ∀ i, Small S R b (fun x => u x i)) : Small S R (max a b+3) (fun x => u x (idx x)) := by
  classical
  apply (sum h (fun i => (t i).two .mul (p i))).rewire
  intro x
  exact (sum_eq_single (idx x) (fun i _ hi => by simp [Ne.symm hi]) (by simp)).trans (by simp)

end Small
end DNF.Arithmetic
