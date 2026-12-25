import DNF.UniformLayers

/-! Concrete generation for a grid. Each reverse sweep builds a
table of child pointers indexed by full grid addresses. -/
namespace DNF.Uniform
open Restriction Run Emit Color Layers
variable {X Y : Domain} {n w b m : X → ℕ} {v : ∀ x, Lines (n x)}
  {f : ∀ x, Emit.Line (n x) (v x).run.coins}

def packed {I : Type} [Numbered I] (w : ℕ) (z : I → Code) :=
  array (Numbered.size I) fun i => binaryCode w (z (Numbered.code.symm i))
section
variable {I : X → Type} [∀ x, Numbered (I x)] {z : ∀ x, I x → Code}
theorem Series.pack (s : Len X I) (h : Series X w z) :
    Fast X (fun x => packed (w x) (z x)) :=
  Tab.make (v := fun x i => binaryCode (w x) (z x (Numbered.code.symm i))) s
    fun r _ c => h r _ (.decode c.big)
theorem Series.unpack (s : Len X I) (h : Fast X (fun x => packed (w x) (z x))) :
    Series X w z := by
  intro Y r j c
  have a : Tab X (fun x (i : Fin (Numbered.size (I x))) =>
      binaryCode (w x) (z x (Numbered.code.symm i))) := h
  exact ((a.onMap r).get (j := fun y => Numbered.code (j y)) (c.small (s.onMap r))).eq
    fun _ => by simp
end

theorem Idx.update {I : X → Type} [∀ x, Numbered (I x)] {a : ∀ x, Fin (n x) → I x}
    {i : ∀ x, Fin (n x)} {z : ∀ x, I x} (h : Idx X a) (s : Count X n) (d : Rad X I)
    (c : Idx X i) (g : Idx X z) : Idx X (fun x => Function.update (a x) (i x) (z x)) := by
  apply Idx.make s d
  intro Y r j t
  exact (Idx.ite ((Idx.fin t.big).equal (c.onMap r)) (g.onMap r)
    ((h.onMap r).get (d.onMap r) t)).eq fun _ => by simp [Function.update_apply]

structure GridData (X : Domain) {n : X → ℕ} (v : ∀ x, Lines (n x))
    (f : ∀ x, Emit.Line (n x) (v x).run.coins) (b m : X → ℕ) : Prop extends LineData X v f where
  dirs : Count X b
  pads : Count X (fun x => m x^2)
  cells : Poly X (fun x => (v x).width^b x)
  pos : ∀ x, 0 < (v x).width

namespace GridData
theorem onMap (h : GridData X v f b m) (r : Map Y X) :
    GridData Y (fun y => v (r y)) (fun y => f (r y)) (fun y => b (r y)) (fun y => m (r y)) :=
  ⟨h.toLineData.onMap r,h.dirs.onMap r,h.pads.onMap r,h.cells.onMap r,fun _ => h.pos _⟩
theorem length (h : GridData X v f b m) : Count X (fun x => (List.finRange (b x)).length) :=
  h.dirs.eq fun _ => List.length_finRange.symm
theorem positions (h : GridData X v f b m) :
    Len X (fun x => Addresses (b x) (v x).width) :=
  (h.width.big.pow h.length).count (by simp only [List.length_finRange]; exact h.cells)
theorem extra (h : GridData X v f b m) :
    Rad X (fun x => Fin (m x^2) → Rows (n x) (b x)) :=
  (h.dim.word.pow h.dirs).pow h.pads
theorem tapes (h : GridData X v f b m) :
    Rad X (fun x => Procedure.Seeds (v x).run.coins (List.finRange (b x))) :=
  h.coins.word.pow h.length
theorem seed (h : GridData X v f b m) :
    Rad X (fun x => Grid (v x).run (b x) (m x)) :=
  (h.dirs.big.pow h.dim).mul (h.tapes.mul h.extra)
theorem locate (h : GridData X v f b m) :
    Sites X (fun x => (v x).run.locate (b := b x) (m := m x)) := by
  intro Y r s i c d
  have g := h.onMap r
  have u := g.tapes.mul g.extra
  have a := c.left u
  have t := (c.right u).left g.extra
  apply Idx.make g.dim (Num.const 2)
  intro Z q j cj
  let p := r.comp q
  have e := h.onMap p
  have k := ((a.onMap q).get e.dirs.big cj).index e.dirs
  let l (z : Z) := idx ((s (q z)).1 (j z))
  have w : Count Z (fun z => (l z).val) := k
  have b := h.site p _ _ ((t.onMap q).get e.coins.word w) ((d.onMap q).get e.width.big w)
  exact (b.read cj).eq fun _ => (Layers.locate ..).symm

theorem compute (h : GridData X v f b m) (hw : Count X w)
    {t : ∀ x, Procedure.Seeds (v x).run.coins (List.finRange (b x))}
    {d : ∀ x, Addresses (b x) (v x).width → Code} {z : ∀ x, Emit.Matrix (n x) (b x)}
    (ct : Idx X t) (g : Series X w d)
    (a : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (b (r y))), Idx Y i →
      Series Y (fun y => w (r y)) (fun y => z (r y) (i y))) :
    Build X w (fun x => Emit.compute (v x).run (f x) _ (t x) (d x) (z x)) := by
  letI : ∀ x, NeZero (v x).width := fun x => ⟨(h.pos x).ne'⟩
  simp only [Layers.compute]
  let start (x : X) : Layer (b x) (v x).width := fun i => d x (i ∘ (List.finRange (b x)).get)
  let op (x : X) := advance (v x).run (f x) (t x ∘ idx) (z x)
  have len : Len X (fun x => Fin (b x) → Fin (v x).width) :=
    (h.width.big.pow h.dirs).count h.cells
  have init : Series X w start := by
    intro Y r j cj
    apply g r
    apply Idx.make (h.length.onMap r) (h.width.big.onMap r)
    intro Z q i ci
    let p := r.comp q
    have c : Count Z (fun y => ((List.finRange (b (p y))).get (i y)).val) :=
      ci.eq fun _ => by simp [List.get_eq_getElem]
    exact (cj.onMap q).get (h.width.big.onMap p) c
  have full : Series X w (fun x => (List.ofFn (id : Fin (b x) → _)).foldr (op x) (start x)) := by
    apply Series.unpack len
    apply Fast.foldr _ h.dirs (fun _ => id) op start (fun x => packed (w x)) (init.pack len)
    intro Y r i ci u prev
    have prev' := Series.unpack (len.onMap r) prev
    have b := h.onMap r
    have c := (ct.onMap r).get (j := fun y => idx (i y)) b.coins.word ci
    have l := h.code r (hw.onMap r) c (a r i (.fin ci.big))
    apply Series.pack (len.onMap r)
    intro Z q j cj
    apply Build.bind .data (b.width.onMap q) _ (l.onMap q)
    intro A s k ck
    let p := q.comp s
    exact prev' p _ ((cj.onMap s).update (b.dirs.onMap p) (b.width.big.onMap p)
      (Idx.fin (ci.big.onMap p)) ck)
  exact full.atIndex (Idx.make h.dirs h.width.big fun _ _ _ => Idx.zero)

theorem grid [∀ x, NeZero (b x)] (h : GridData X v f b m) (hw : Count X w)
    {t : ∀ x, Grid (v x).run (b x) (m x)} {d : ∀ x, Addresses (b x) (v x).width → Code}
    {z : ∀ x, Fin (n x) → Code} (ct : Idx X t) (g : Series X w d) (a : Series X w z) :
    Build X w (fun x => Emit.grid (v x).run (f x) (t x) (d x) (z x)) := by
  have q := h.tapes.mul h.extra
  have paint := ct.left q
  have tapes := (ct.right q).left h.extra
  have pads := (ct.right q).right h.extra
  unfold Emit.grid
  apply Build.gate _ hw .div (.num h.pads.big)
  apply Build.sum hw h.pads
  intro Y r i ci
  have y := (pads.onMap r).get ((h.dim.word.pow h.dirs).onMap r) (ci.index (h.pads.onMap r))
  apply (h.onMap r).compute (hw.onMap r) (tapes.onMap r) (g.onMap r)
  intro Z u j cj W s k ck
  let p := u.comp s
  let l := r.comp p
  have d := h.onMap l
  have t := ck.index d.dim
  have c := (paint.onMap l).get d.dirs.big t
  have x := cj.onMap s
  have zero : Idx W (fun i => (0 : Fin (b (l i)))) := .zero
  have swap := Idx.ite (x.equal zero) c (Idx.ite (x.equal c) zero x)
  have z' := ((y.onMap p).get d.dim.word (swap.index d.dirs)).read t
  exact (Build.ite (swap.equal zero) (a l k ck) (Build.flag z')).eq fun _ => by
    simp only [pad,pad.insertCode,Equiv.swap_apply_def]; rfl
end GridData
end DNF.Uniform
