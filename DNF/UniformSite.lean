import DNF.UniformFold

/-! The address phase: matrix-vector products over the two-element
field, binary coordinate names, and the shifts for each bucket. -/
namespace DNF.Uniform
open Numbered Restriction Bucket Finset
variable {X Y : Domain} {n b : X → ℕ} {P : ∀ x, Plan (n x)}

theorem Idx.read {v : ∀ x, Word (n x)} {i : ∀ x, Fin (n x)}
    (h : Idx X v) (g : Count X (fun x => (i x).val)) :
    Idx X (fun x => v x (i x)) := h.get (Num.const 2) g

theorem Test.character {v u : ∀ x, Word (n x)} (s : Count X n)
    (h : Idx X v) (g : Idx X u) : Test X (fun x => Run.character (v x) (u x) = -1) := by
  let z (x : X) := univ.filter fun i => (v x i && u x i) = true
  have c : Count X (fun x => (z x).card) := by
    apply Count.card (I := fun x => Fin (n x)) s
    intro Y r i a
    have j := a.index (s.onMap r)
    exact (((h.onMap r).read j).bool.and ((g.onMap r).read j).bool).iff fun _ => by simp [z]
  apply ((c.big.mod (.const 2)).equal (.const 1)).iff
  intro x
  have e : Run.character (v x) (u x) = (-1:ℚ)^(z x).card := by
    rw [← prod_const]; simp only [z,prod_filter,Run.character]
  rw [e]
  generalize (z x).card = k
  conv_rhs => lhs; rw [← Nat.mod_add_div k 2,pow_add,pow_mul]
  rcases show k%2 = 0 ∨ k%2 = 1 by omega with a|a <;> norm_num [a]

structure BucketData (X : Domain) {n : X → ℕ} (P : ∀ x, Plan (n x)) : Prop where
  dim : Count X n
  bins : Num X (fun x => (P x).q)
  digits : Count X (fun x => (P x).d)
  rows : Count X (fun x => (P x).l)
  addr : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Idx Y i →
    Idx Y (fun y => (P (r y)).addr (i y))

namespace BucketData
theorem onMap (a : BucketData X P) (r : Map Y X) : BucketData Y (fun y => P (r y)) :=
  ⟨a.dim.onMap r,a.bins.onMap r,a.digits.onMap r,a.rows.onMap r,fun s => a.addr (r.comp s)⟩
theorem seed (a : BucketData X P) : Rad X (fun x => Bucket.Seed (n x) (P x).l) :=
  (a.dim.word.pow a.rows).mul a.dim.word
theorem tape (a : BucketData X P) : Rad X (fun x => Tape (P x)) :=
  (a.bins.pow a.dim).mul a.seed
theorem pos (a : BucketData X P) : Rad X (fun x => Position (P x)) :=
  (a.bins.mul a.digits.big.succ).succ.mul a.rows.word

theorem shift {u : ∀ x, Bins (n x) (P x).q} {i : ∀ x, Index (P x).q (P x).d}
    {j : ∀ x, Fin (n x)} (a : BucketData X P) (hu : Idx X u) (hi : Idx X i) (hj : Idx X j) :
    Idx X (fun x => Bucket.shift (P x).addr (u x) (i x) (j x)) := by
  apply Idx.ofCode (Num.const 2)
  apply Fast.byOpt hi
  · intro Y r e
    simp only [e,Bucket.shift]; exact .lit _
  intro Y r k c e
  have z := c.left (a.digits.onMap r).big.succ
  have f := (hu.onMap r).get (a.bins.onMap r) ((hj.onMap r).index (a.dim.onMap r))
  have p := f.equal z
  have recast (y) : i (r y) = some ((k y).1,(k y).2) := e y
  simp only [recast]
  apply Fast.byOpt (c.right (a.digits.onMap r).big.succ)
  · intro Z t d
    simp only [d,Bucket.shift,signal]
    exact (Idx.ite (p.onMap t) (.bit true) (.bit false)).codeFast
  intro Z t l hl d
  simp only [d,Bucket.shift,signal]
  have m := ((a.addr r _ (hj.onMap r)).onMap t).read (hl.index (a.digits.onMap (r.comp t)))
  exact (Idx.ite (p.onMap t) m (.bit false)).codeFast

theorem location {v : ∀ x, Tape (P x)} {i : ∀ x, Position (P x)}
    (a : BucketData X P) (hv : Idx X v) (hi : Idx X i) :
    Idx X (fun x => Run.location (P x) (v x) (i x)) := by
  have u := hv.left a.seed
  have y := hv.right a.seed
  have m := y.left a.dim.word
  have z := y.right a.dim.word
  have d := hi.left a.rows.word
  have t := hi.right a.rows.word
  apply Idx.make a.dim (Num.const 2)
  intro Y r j c
  have v' : Idx Y (fun y k => (v (r y)).2.1 k (j y)) := by
    apply Idx.make (a.rows.onMap r) (Num.const 2)
    intro Z s l e
    exact ((m.onMap (r.comp s)).get (a.dim.word.onMap (r.comp s)) e).read (c.onMap s)
  have f := (a.onMap r).shift (u.onMap r) (d.onMap r) (Idx.fin c.big)
  have b := (Test.character (a.rows.onMap r) (t.onMap r) v').dec
  exact Idx.ofBool (((z.onMap r).read c).bool.xor (f.bool.xor b.bool))

theorem trial (a : BucketData X P) (w : Num X b) : Rad X (fun x => Local.Trial (P x) (b x)) :=
  (w.pow a.dim).mul (a.dim.word.mul a.tape)

theorem mask [∀ x, NeZero (b x)] {v : ∀ x, Local.Trial (P x) (b x)}
    {i : ∀ x, Position (P x)}
    (a : BucketData X P) (w : Num X b) (hv : Idx X v) (hi : Idx X i) :
    Idx X (fun x => Local.maskBit (Local.free (v x).1)
      (Run.location (P x) (v x).2.2 (i x)) (v x).2.1) := by
  have p := hv.left (a.dim.word.mul a.tape)
  have z := hv.right (a.dim.word.mul a.tape)
  have t := a.location (z.right a.tape) hi
  apply Idx.make a.dim (Num.const 2)
  intro Y r j c
  have m := ((p.onMap r).get (w.onMap r) c).val.equal (.const 0)
  have e := m.iff (q := fun y => j y ∈ Local.free (v (r y)).1) fun y => by
    simp only [Local.free,mem_filter,mem_univ,true_and]
    change ((v (r y)).1 (j y)).val = _ ↔ _
    exact Fin.val_eq_zero_iff
  exact Idx.ite e ((t.onMap r).read c) (((z.left a.tape).onMap r).read c)
end BucketData
end DNF.Uniform
