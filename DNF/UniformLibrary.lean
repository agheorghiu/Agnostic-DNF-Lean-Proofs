import DNF.UniformMenu

/-! One loop through the description. Only the local truth table, the
named coordinates and pending literals are carried between iterations. -/
noncomputable section
namespace DNF.Uniform.Library
open Data Restriction Naming Naming.Table Finset
variable {X : Domain} {n k D : X → ℕ}

def storeState {n k : ℕ} (v : Table.State n k) :=
  pair (db v.1) (pair (db v.2.1) (listing v.2.2))

theorem step {v : ∀ x, Table.State (n x) (k x)} {i : ∀ x, Token (k x)}
    (h : Library X n k) (d : Count X D) (c : Idx X i)
    (a : DB X (fun x => (v x).1)) (b : DB X (fun x => (v x).2.1))
    (l : Listed X (fun x => (v x).2.2)) (lim : ∀ x, (v x).2.1.card ≤ k x) :
    Fast X (fun x => storeState (Table.step (D x) (i x) (v x))) := by
  apply Fast.byOpt c
  · intro Y r e; simp only [e,Table.step]
    exact (Fast.pair a (Fast.pair b l.1)).onMap r
  intro Y r j cj e
  have t := h.onMap r
  have u := (l.onMap r).cons (cj.right t.lit)
  have f := a.onMap r
  have g := b.onMap r
  have recast (y) : i (r y) = some ((j y).1,(j y).2) := e y
  simp only [recast]
  apply Fast.byOpt (cj.left t.lit)
  · intro Z p z; simp only [z,Table.step]
    exact (Fast.pair f (Fast.pair g u.1)).onMap p
  intro Z p w cw ew
  simp only [ew]
  apply cw.bool.cases
  · intro W s es; simp only [es,Table.step]
    let q := p.comp s
    have o := t.onMap q
    have m := o.menu (d.onMap (r.comp q)) (f.onMap q) (g.onMap q) (fun _ => lim _)
    refine Fast.pair ?_ (Fast.pair (g.onMap q) (.const (pair (num 0) (num 0))))
    apply DB.make (I := fun y => Word (k (r (q y)))) o.rows
    intro A z x cx
    let i := q.comp z
    have j := (o.onMap z).hit (u.onMap i) (Idx.resize (o.slots.onMap z) (o.dim.onMap z) cx)
      (m := fun y => Table.menu (D (r (i y))) (v (r (i y))).1 (v (r (i y))).2.1)
      ⟨m.len.onMap z,fun p' => m.get (z.comp p')⟩
    exact (((f.onMap i).get (t.rows.onMap i) cx).and j).iff fun _ => by rw [mem_filter]; rfl
  intro W s es
  have z (y) := Bool.eq_false_iff.mpr (es y)
  simp only [z,Table.step]
  let q := p.comp s
  have o := t.onMap q
  refine Fast.pair ?_ (Fast.pair ?_ (.const (pair (num 0) (num 0))))
  · apply DB.make (I := fun y => Word (k (r (q y)))) o.rows
    intro A e x cx
    let i := q.comp e
    have j := (o.onMap e).matchTest (u.onMap i)
      (Idx.resize (o.slots.onMap e) (o.dim.onMap e) cx)
    exact (((f.onMap i).get (t.rows.onMap i) cx).and j.not).iff fun _ => by
      simp only [mem_filter,Bool.not_eq_true',Bool.not_eq_true]; rfl
  · have a := o.mentions (u.onMap q)
    apply DB.make (I := fun y => Fin (n (r (q y)))) o.dim
    intro A e x cx
    exact (((g.onMap (q.comp e)).get (o.dim.onMap e) cx).or
      ((a.onMap e).get (o.dim.onMap e) cx)).iff fun _ => by rw [mem_union]; rfl

theorem run {u : ∀ x, Code (k x)} (h : Library X n k) (d : Count X D) (c : Idx X u) :
    Fast X (fun x => storeState (Table.run (n x) (D x) (List.ofFn (u x)))) := by
  let s (x : X) (j : ℕ) := Table.run (n x) (D x) ((List.ofFn (u x)).drop j)
  apply Fast.down h.slots (fun x j _ => storeState (s x j))
  · have a : DB X (fun x => (univ : Rows (k x))) := by
      apply DB.make (I := fun x => Word (k x)) h.rows
      intro Y r i _; simp; exact Test.const _
    have b : DB X (fun x => (∅ : Description.Names (n x))) := by
      apply DB.make (I := fun x => Fin (n x)) h.dim
      intro Y r i _; simp; exact Test.const _
    apply (Fast.pair a (Fast.pair b (Fast.const (pair (num 0) (num 0))))).eq
    intro x; simp only [s,List.drop_eq_nil_of_le (by simp : (List.ofFn (u x)).length ≤ k x)]; rfl
  intro Y r i ci prev
  let v (y : Y) := s (r y) ((i y).val+1)
  have b (y : Y) := local_sizes (n := n (r y)) (D := D (r y))
    ((List.ofFn (u (r y))).drop ((i y).val+1)) (by simp)
  have l : Listed Y (fun y => (v y).2.2) :=
    ⟨prev.snd.snd,(h.slots.bound.onMap r).mono fun y => (b y).2.2.1⟩
  have a := (c.onMap r).get (h.token.onMap r) ci
  apply (step (v := v) (h.onMap r) (d.onMap r) a prev.fst prev.snd.fst l
    (fun y => (b y).2.1)).eq
  intro y; dsimp only [v,s]
  rw [List.drop_eq_getElem_cons (by simp : (i y).val < (List.ofFn (u (r y))).length)]
  simp only [List.getElem_ofFn,Fin.eta]; rfl

theorem finish {u : ∀ x, Code (k x)} (h : Library X n k) (d : Count X D) (c : Idx X u) :
    DB X (fun x => Table.finish (D x) (Table.run (n x) (D x) (List.ofFn (u x)))) := by
  let v (x : X) := Table.run (n x) (D x) (List.ofFn (u x))
  have s := h.run d c
  have a : DB X (fun x => (v x).1) := s.fst
  have b : DB X (fun x => (v x).2.1) := s.snd.fst
  have m := h.menu d a b fun x =>
    (local_sizes (n := n x) (D := D x) (List.ofFn (u x)) (by simp)).2.1
  apply DB.make (I := fun x => Word (k x)) h.rows
  intro Y r z cz
  simp only [Table.finish,mem_filter]
  apply ((a.onMap r).get (h.rows.onMap r) cz).and
  apply Test.all (m.len.onMap r)
  intro Z t j cj
  exact (m.get (r.comp t) j _ cj
    ((Idx.resize (h.slots.onMap r) (h.dim.onMap r) cz).onMap t)).not

theorem raw {v : ∀ x, Raw (k x)} {z : ∀ x, Word (k x)}
    (h : Library X n k) (c : Idx X v) (a : Idx X z) :
    Test X (fun x => z x ∈ generate (n x) (.inl (v x))) := by
  simp only [generate,mem_filter,mem_univ,true_and]
  apply Test.all h.slots
  intro Y r j cj
  apply Test.imp
  · apply Test.any (h.slots.onMap r)
    intro Z t i ci
    apply Test.existsIdx (I := fun _ => Bool) (.const 2)
    intro W u b d
    let p := r.comp (t.comp u)
    exact ((c.onMap p).get (h.lit.succ.onMap p) (ci.onMap u)).equal
      ((Idx.fin (cj.big.onMap (t.comp u))).pair d (Num.const 2)).some
  apply Test.any (h.slots.onMap r)
  intro Z t i ci
  let p := r.comp t
  exact ((c.onMap p).get (h.lit.succ.onMap p) ci).equal
    ((Idx.fin (cj.big.onMap t)).pair ((a.onMap p).read ci) (Num.const 2)).some

theorem book {v : ∀ x, Templates (k x)} {z : ∀ x, Word (k x)}
    (h : Library X n k) (c : Idx X v) (a : Idx X z) :
    Idx X (fun x => Run.library (n x) (k x) (v x) (z x)) := by
  simp only [Run.library,Run.cache_eq]
  apply Test.dec
  apply Fast.bySum c (h.lit.succ.pow h.slots)
  · intro Y r i ci e
    simp only [e]; exact (h.onMap r).raw ci (a.onMap r)
  intro Y r i ci e
  have recast (y) : v (r y) = .inr ((i y).1,(i y).2) := e y
  simp only [recast]
  have f := h.onMap r
  have b := (f.token.pow f.slots).succ
  have d := ((ci.left b).index f.slots).succ
  apply Fast.byOpt (ci.right b)
  · intro Z t g; simp [g,generate]; exact .const _
  intro Z t u cu g
  simp only [g,generate]
  exact ((f.onMap t).finish (d.onMap t) cu).get (f.rows.onMap t) (a.onMap (r.comp t))
end DNF.Uniform.Library
