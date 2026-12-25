import DNF.UniformChain

/-! Uniform execution, comparison of validation counts, and extraction
of the selected predictor. The same comparison rule handles tied scores
and the case of an empty validation array. -/
namespace DNF.Uniform
open Restriction Run Hardware
variable {X Y : Domain} {n R w : X → ℕ} {I : X → Type} [∀ x, Numbered (I x)]

theorem Idx.minimize {v : ∀ x, I x → ℚ} {i : ∀ x, I x} (s : Len X I)
    (h : ∀ x j, earlier (v x) (i x) j)
    (g : ∀ {Y} (r : Map Y X) (a b : ∀ y, I (r y)), Idx Y a → Idx Y b →
      Test Y (fun y => earlier (v (r y)) (a y) (b y))) : Idx X i := by
  apply Idx.find s
  intro Y r j cj
  apply (Test.forallIdx (p := fun y k => earlier (v (r y)) (j y) k) (s.onMap r)
    fun t _ c => g (r.comp t) _ _ (cj.onMap t) c).iff
  intro y
  constructor
  · intro e
    have a := h (r y) (j y)
    have b := e (i (r y))
    have q := le_antisymm a.1 b.1
    exact Numbered.code.injective (le_antisymm (a.2 q) (b.2 q.symm))
  · intro e; rw [← e]; exact h _

theorem Idx.binaryMin {p : ∀ x, I x → Prop} [∀ x i, Decidable (p x i)]
    {z : ∀ x, I x} (s : Len X I)
    (g : ∀ {Y} (r : Map Y X) (a : ∀ y, I (r y)), Idx Y a →
      Test Y (fun y => p (r y) (a y))) :
    Idx X (fun x => Run.scan (fun j => if p x j then 0 else 1) (Numbered.enumerate _) (z x)) := by
  apply Idx.minimize (v := fun x j => if p x j then 0 else 1) s
    (fun _ j => Run.least _ _ _ j (.inr (Numbered.mem j)))
  intro Y r a b ca cb
  have u := g r a ca
  have v := g r b cb
  apply ((v.imp u).and ((u.same v).imp (ca.val.le cb.val))).iff
  intro y
  by_cases ha : p (r y) (a y) <;> by_cases hb : p (r y) (b y) <;>
    norm_num [earlier,ha,hb]

theorem Idx.registers {v : ∀ x, Word (n x)} (h : Idx X v) (s : Count X n) :
    Fast X (fun x => bus regs (banks (Emit.registers (v x)))) := by
  let f (x : X) (i : Fin (n x)) := frac (encode (Emit.bit (v x i)))
  have t : Tab X f := by
    apply Tab.make s
    intro Y r i c
    apply (((h.onMap r).read c).bool.cond (Fast.const (frac (encode 1)))
      (Fast.const (frac (encode 0)))).eq
    intro y; simp only [f,Emit.bit]; split <;> rfl
  have l {A : Type} (g : A → Data) (a : List A) : cells id (a.map g) = cells g a := by
    induction a with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,cells,cells,ih]; rfl
  apply (Fast.pair t (Fast.zero.pair (Fast.zero.pair Fast.zero))).eq
  intro x
  change Data.pair (array _ (f x)) _ = Data.pair
    (cells frac ((List.ofFn (Emit.bit ∘ v x ∘ Numbered.code.symm)).map encode)) _
  rw [← l,List.map_ofFn,List.map_ofFn]; rfl

theorem Generates.predict {v : ∀ x, Word (n x)} {a : X → Predictor}
    (h : Generates X a) (b : Poly X (fun x => (a x).size)) (s : Count X n) (c : Idx X v) :
    Idx X (fun x => Hardware.predict (a x) (v x)) :=
  .ofBool (.ofBit (h.run b (w := fun x => banks (Emit.registers (v x))) (c.registers s)))

def precision (r : ℕ) := r^112+1
theorem Count.prec (c : Count X R) : Count X (fun x => precision (R x)) := (c.pow 112).succ

theorem Build.chip {e : X → Emit.Code} (g : Build X w e) :
    Generates X (fun x => predictor (w x) (e x)) :=
  g.gen.pipe ((Generates.const _).pipe (.const _))

theorem chipBound {e : X → Emit.Code} (s : Count X R)
    (h : ∀ x, (e x).size ≤ R x ^ 102) :
    Poly X (fun x => (predictor (precision (R x)) (e x)).size) :=
  (((s.bound.pow 102).mul ((Poly.const 100000).mul
    (s.prec.bound.succ.pow 3))).add (.const 4)).mono fun x =>
      (predictor_size ..).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (h x)) _)

theorem chipExact {n R : ℕ} [Fact (4 ≤ R)] {e : Emit.Code} {v : Word n} {b : Bool}
    (g : Emit.Good (Emit.Input v) R 102 e (Emit.bit b)) :
    Hardware.predict (predictor (precision R) e) v = b := by
  apply predict_ok (Nat.lt_succ_self _)
  rw [(g.3.checked (Emit.input_ready v) ((Arithmetic.width_mono g.2).trans Emit.Pool.cap_size)).2,g.1]

structure PoolData (X : Domain) {n : X → ℕ} (p : ∀ x, Emit.Pool (n x)) (R : X → ℕ) : Prop where
  dim : Count X n
  budget : Count X R
  count : Count X (fun x => (p x).count)
  tests : Count X (fun x => (p x).tests)
  valid : ∀ x, (p x).Valid (R x)
  bound : ∀ x, 4 ≤ R x
  codes : Series X (fun x => precision (R x)) (fun x => (p x).candidate)
  sample : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (p (r y)).tests), Idx Y i →
    Idx Y (fun y => (p (r y)).sample (i y))

namespace PoolData
variable {p : ∀ x, Emit.Pool (n x)}
theorem onMap (h : PoolData X p R) (r : Map Y X) :
    PoolData Y (fun y => p (r y)) (fun y => R (r y)) :=
  ⟨h.dim.onMap r,h.budget.onMap r,h.count.onMap r,h.tests.onMap r,fun _ => h.valid _,
    fun _ => h.bound _,h.codes.onMap r,fun q => h.sample (r.comp q)⟩

variable {i j : ∀ x, Fin (p x).count}
theorem size (h : PoolData X p R) (i : ∀ x, Fin (p x).count) :
    Poly X (fun x => (predictor (precision (R x)) ((p x).candidate (i x))).size) := by
  apply chipBound h.budget
  intro x; obtain ⟨_,g⟩ := h.valid x (i x) (fun _ => false); exact g.2

theorem eval (h : PoolData X p R) {v : ∀ x, Word (n x)} (a : Idx X i) (c : Idx X v) :
    Idx X (fun x => (((p x).candidate (i x)).predict (v x)).1) := by
  apply ((h.codes.atIndex a).chip.predict (h.size i) h.dim c).eq
  intro x
  letI : Fact (4 ≤ R x) := ⟨h.bound x⟩
  obtain ⟨_,g⟩ := h.valid x (i x) (v x)
  exact (chipExact g).trans (Emit.Code.predict_ok g.1).1.symm

def errors {n : ℕ} (p : Emit.Pool n) (i : Fin p.count) :=
  (Finset.univ.filter fun j : Fin p.tests =>
    (p.sample j).2 ≠ ((p.candidate i).predict (p.sample j).1).1).card

theorem tally (h : PoolData X p R) (a : Idx X i) :
    Count X (fun x => errors (p x) (i x)) := by
  unfold errors
  apply Count.card (I := fun x => Fin (p x).tests) h.tests
  intro Y r k c
  have t := h.sample r k c
  have v := (h.onMap r).eval (a.onMap r) (t.left (Num.const 2))
  exact ((t.right (Num.const 2)).equal v).not.iff fun _ => by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem order {n : ℕ} (p : Emit.Pool n) (i j : Fin p.count) :
    earlier p.scores.value i j ↔ errors p i ≤ errors p j ∧ (errors p i = errors p j → i ≤ j) := by
  have score (k : Fin p.count) : p.scores.value k = (errors p k:ℚ)/p.tests := by
    have e (x y : Bool) : (1-Run.label x*Run.label y)/2 = (if x ≠ y then (1:ℚ) else 0) := by
      cases x <;> cases y <;> norm_num [Run.label]
    simp only [Emit.Pool.scores,Meter.scores,Measured.values,Emit.Pool.run,e,
      Finset.sum_boole,errors]
  rw [earlier,score,score]
  by_cases h : p.tests = 0
  · have z (k) : errors p k = 0 := Nat.eq_zero_of_le_zero
      ((Finset.card_le_univ _).trans_eq ((Fintype.card_fin _).trans h))
    simp only [z,le_refl,true_and]; rfl
  have l : (0:ℚ) < p.tests := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [div_le_div_iff_of_pos_right l,div_left_inj' l.ne',Nat.cast_le,Nat.cast_inj]
  rfl

theorem winner (h : PoolData X p R) : Idx X (fun x => (p x).index) := by
  apply Idx.minimize (v := fun x => (p x).scores.value) h.count
  · intro x j
    simp only [Emit.Pool.index,minimum,cache_eq]
    exact Run.least _ _ _ _ (.inr (Numbered.mem _))
  intro Y r i j a b
  have f := ((h.onMap r).tally a).big
  have g := ((h.onMap r).tally b).big
  exact ((f.le g).and ((f.equal g).imp (a.val.le b.val))).iff fun _ => (order ..).symm
end PoolData
end DNF.Uniform
