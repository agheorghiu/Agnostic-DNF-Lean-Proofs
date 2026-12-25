import DNF.UniformFinders

/-! Generate the residuals and selection expressions for one stage.
All dependencies of a stage are generated from its public dimensions,
its tape and the indices of the old registers. -/
namespace DNF.Uniform
open Restriction Run Run.Finder Update.Search Emit
variable {X Y : Domain} {n N T w : X → ℕ} {P S I : X → Type}
  [∀ x, Numbered (P x)] [∀ x, Numbered (S x)] [∀ x, Numbered (I x)]
  {a : ∀ x, Finder (n x) (S x) (P x) (I x)}
  {p : ∀ x, Emit.Search (n x) (S x) (P x) (I x)}

theorem Idx.zero {n : X → ℕ} [∀ x, NeZero (n x)] :
    Idx X (fun x => (0 : Fin (n x))) := Num.const 0
theorem Idx.tail {v : ∀ x, Fin (T x+1) → S x} (h : Idx X v) (s : Rad X S)
    (t : Count X T) : Idx X (fun x => Fin.tail (v x)) := by
  apply Idx.make t s
  intro Y r i c
  exact (h.onMap r).get (j := fun y => (i y).succ) (s.onMap r) c.succ

structure Layout (X : Domain) {n : X → ℕ} {P S I : X → Type}
    [∀ x, Numbered (P x)] [∀ x, Numbered (S x)] [∀ x, Numbered (I x)]
    (a : ∀ x, Finder (n x) (S x) (P x) (I x))
    (p : ∀ x, Emit.Search (n x) (S x) (P x) (I x)) (N : X → ℕ) : Prop where
  dim : Count X n
  draws : Count X N
  sites : Len X P
  seeds : Rad X S
  candidates : Len X I
  addr : Sites X (fun x => (a x).addr)
  search : Searches X p

namespace Layout
theorem onMap (h : Layout X a p N) (r : Map Y X) :
    Layout Y (fun y => a (r y)) (fun y => p (r y)) (fun y => N (r y)) :=
  ⟨h.dim.onMap r,h.draws.onMap r,h.sites.onMap r,h.seeds.onMap r,h.candidates.onMap r,
   h.addr.onMap r,h.search.onMap r⟩
theorem sample (h : Layout X a p N) : Rad X (fun x => Fin (N x) → Word (n x)) :=
  h.dim.word.pow h.draws
theorem stage (h : Layout X a p N) :
    Rad X (fun x => Stage (S x) (Word (n x)) (N x)) := h.seeds.mul h.sample
theorem pos (h : Layout X a p N) : Len X (fun x => Pos (P x) (N x)) := h.sites.add h.draws
theorem slot (h : Layout X a p N) (t : Count X T) :
    Len X (fun x => Slot (P x) (N x) (T x)) := t.mul h.pos

theorem site (h : Layout X a p N) (t : Count X T)
    {s : ∀ x, Roll (S x) (n x) (N x) (T x)} {j : ∀ x, Slot (P x) (N x) (T x)}
    (c : Idx X s) (i : Idx X j) : Idx X (fun x => (a x).site (s x) (j x)) := by
  have z := c.get h.stage ((i.left h.pos.big).index t)
  apply Idx.ofCode h.dim.word
  unfold Finder.site Finder.point
  apply Fast.bySum (i.right h.pos.big) h.sites.big
  · intro Y r k ck e; simp only [e,Sum.elim_inl]
    exact (h.addr r _ k ((z.left h.sample).onMap r) ck).codeFast
  intro Y r k ck e; simp only [e,Sum.elim_inr]
  exact (((z.right h.sample).onMap r).get (h.dim.word.onMap r)
    (ck.index (h.draws.onMap r))).codeFast

variable {v : ∀ x, Stage (S x) (Word (n x)) (N x)}
  {y : ∀ x, Pos (P x) (N x) → Code} {u : ∀ x, Fin (N x) → Code}

theorem estimates (h : Layout X a p N) (hw : Count X w) (s : Idx X v)
    (d : Series X w y) (b : Series X w u) :
    Series X w (fun x i => Code.gate .div (Emit.sum fun j => Code.gate .mul (y x (.inr j))
      (p x (v x).1 (y x ∘ Sum.inl) i (flag ∘ (v x).2 j) (u x j))) (.num (N x))) := by
  intro Y r i ci
  apply Build.gate _ (hw.onMap r) .div (.num (h.draws.big.onMap r))
  apply Build.sum (hw.onMap r) (h.draws.onMap r)
  intro Z q j cj
  let f := r.comp q
  have t := h.onMap f
  have k := hw.onMap f
  have m := ((s.right h.sample).onMap f).get t.dim.word (cj.index t.draws)
  apply Build.gate (d f _ (cj.inr t.sites.big)) k .mul
  apply h.search f k ((s.left h.sample).onMap f) _ (ci.onMap q)
    (Series.flag m t.dim) (b f j cj)
  intro A l a ca
  exact d (f.comp l) _ (ca.inl _)

theorem atPoint (h : Layout X a p N) (t : Count X T)
    {s : ∀ x, Roll (S x) (n x) (N x) (T x)} {z : ∀ x, Fin (n x) → Code}
    {j : ∀ x, Option (Slot (P x) (N x) (T x))}
    (c : Idx X s) (f : Series X w z) (i : Idx X j) :
    Series X w (fun x => (j x).elim (z x) (fun k => flag ∘ (a x).site (s x) k)) := by
  intro Y r k ck
  unfold Build
  apply Fast.byOpt (i.onMap r)
  · intro Z q e; simp only [e,Option.elim_none]; exact f (r.comp q) _ (ck.onMap q)
  intro Z q l cl e; simp only [e,Option.elim_some]
  let u := r.comp q
  have a := (h.onMap u).site (t.onMap u) (c.onMap u) cl
  exact Build.flag (a.read ((ck.onMap q).index (h.dim.onMap u)))

theorem restIndex (h : Layout X a p N) {j : ∀ x, Option (Slot (P x) (N x) (T x))}
    (c : Idx X j) (t : Count X T) : Idx X (fun x => (j x).map rest) := by
  apply Idx.ofCode (h.slot t.succ).big.succ
  apply Fast.byOpt c
  · intro Y r e; simp only [e,Option.map_none]; exact Fast.zero
  intro Y r i ci e; simp only [e,Option.map_some]
  have m := h.pos.big.onMap r
  have s : Idx Y (fun y => (i y).1.succ) := .fin (ci.left m).val.succ
  exact (s.pair (ci.right m) m).some.codeFast
end Layout
end DNF.Uniform
