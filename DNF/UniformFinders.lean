import DNF.UniformRecover
import DNF.UniformLibrary

/-! The two candidate families and their nonadaptive query maps. -/
namespace DNF.Uniform
open Restriction Bucket Emit
variable {X Y : Domain} {n k w r b t B : X → ℕ} {P : ∀ x, Plan (n x)}
  {S A I : X → Type} [∀ x, Numbered (S x)] [∀ x, Numbered (A x)] [∀ x, Numbered (I x)]

def Sites (X : Domain) {n : X → ℕ} {S A : X → Type}
    [∀ x, Numbered (S x)] [∀ x, Numbered (A x)] (v : ∀ x, S x → A x → Word (n x)) :=
  ∀ ⦃Y⦄ (m : Map Y X) (s : ∀ y, S (m y)) (a : ∀ y, A (m y)), Idx Y s → Idx Y a →
    Idx Y (fun y => v (m y) (s y) (a y))

def Searches (X : Domain) {n : X → ℕ} {S A I : X → Type}
    [∀ x, Numbered (S x)] [∀ x, Numbered (A x)] [∀ x, Numbered (I x)]
    (v : ∀ x, Emit.Search (n x) (S x) (A x) (I x)) :=
  ∀ ⦃Y⦄ (m : Map Y X) {w : Y → ℕ} {s : ∀ y, S (m y)} {d : ∀ y, A (m y) → Code}
    {i : ∀ y, I (m y)} {z : ∀ y, Fin (n (m y)) → Code} {u : Y → Code},
    Count Y w → Idx Y s → Series Y w d → Idx Y i → Series Y w z → Build Y w u →
    Build Y w (fun y => v (m y) (s y) (d y) (i y) (z y) (u y))

theorem Sites.onMap {a : ∀ x, S x → A x → Word (n x)} (h : Sites X a) (m : Map Y X) :
    Sites Y (fun y => a (m y)) := fun ⦃_⦄ p => h (m.comp p)
theorem Searches.onMap {a : ∀ x, Emit.Search (n x) (S x) (A x) (I x)}
    (h : Searches X a) (m : Map Y X) : Searches Y (fun y => a (m y)) := fun ⦃_⦄ p => h (m.comp p)

theorem BucketData.paritySites (a : BucketData X P) (hr : Count X r) :
    Sites X (fun x => (Run.parities (P x) (r x)).addr) := by
  intro Y m s i c d
  have p := a.onMap m
  exact p.location (c.get p.tape ((d.left p.pos).index (hr.onMap m))) (d.right p.pos)

theorem BucketData.testSites [∀ x, NeZero (b x)] (a : BucketData X P) (hr : Count X r)
    (hb : Num X b) (k t B : X → ℕ) :
    Sites X (fun x => (Run.descriptions (P x) (b x) (k x) (t x) (r x) (B x)).addr) := by
  intro Y m s i c d
  have p := a.onMap m
  have z := hb.onMap m
  exact p.mask z (c.get (p.trial z) ((d.left p.pos).index (hr.onMap m))) (d.right p.pos)

theorem BucketData.parities (a : BucketData X P) (hr : Count X r)
    (size : Poly X (fun x => r x*2^(P x).l)) :
    Searches X (fun x => Emit.parities (P x) (r x)) := by
  intro Y m w s d i z u hw cs g ci hz _
  unfold Emit.parities Build
  apply Fast.byOpt ci
  · intro Z p e
    simp only [e,Option.elim_none]
    exact Build.parity (hw.onMap p) (a.dim.onMap (m.comp p))
      (fun ⦃_⦄ _ _ _ => Build.lit 0) (hz.onMap p)
  intro Z p j cj e
  simp only [e,Option.elim_some]
  let v := m.comp p
  have o := a.onMap v
  have b := cj.left o.rows.word
  have l := o.rows.word.count ((size.onMap v).mono
    fun y => Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (j y).1.isLt))
  have t := (cs.onMap p).get o.tape (b.index (hr.onMap v))
  apply Build.parity (hw.onMap p) o.dim _ (hz.onMap p)
  apply o.recover (hw.onMap p) l (t.left o.seed) (cj.right o.rows.word)
    (v := fun y x => d (p y) ((j y).1,x))
  intro W q i ci
  exact g (p.comp q) _ ((b.onMap q).pair ci (o.pos.onMap q))

theorem Build.table {f : ∀ x, Naming.Templates (k x)} {z : ∀ x, Fin (k x) → Code}
    (h : Library X n k) (hw : Count X w) (a : Idx X f) (g : Series X w z) :
    Build X w (fun x => Emit.table (Run.library (n x) (k x) (f x)) (z x)) := by
  apply Build.pick hw h.rows
  · intro Y r i c; exact Build.equal (hw.onMap r) (h.slots.onMap r) (g.onMap r) c
  intro Y r i c; exact .flag ((h.onMap r).book (a.onMap r) c)

set_option maxHeartbeats 1200000 in
theorem BucketData.tests [∀ x, NeZero (b x)] (a : BucketData X P) (hr : Count X r)
    (hb : Num X b) (l : Library X n k) (ht : Count X t) (hd : Num X B)
    (size : Poly X (fun x => r x*2^(P x).l)) :
    Searches X (fun x => Emit.descriptions (P x) (b x) (k x) (t x) (r x) (B x)) := by
  intro Y m w s d i z u hw cs g ci hz hu
  unfold Emit.descriptions Build
  apply Fast.bySum ci ((((Num.const 2).mul hd).succ.succ).onMap m)
  · intro Z p j cj e
    simp only [e,Sum.elim_inl]
    apply Fast.byOpt cj
    · intro W q v; simp only [v,Option.elim_none]
      exact (Build.lit 1).unary (hw.onMap (p.comp q)) .neg
    intro W q y cy v; simp only [v,Option.elim_some]
    let f := p.comp q
    have hw' := hw.onMap f
    have v' := hd.onMap (m.comp f)
    exact ((((hu.onMap f).gate hw' .mul (.num v')).gate hw' .sub (.num cy.val)).gate
      hw' .add (.num v')).unary hw' .sign
  intro Z p j cj e
  simp only [e,Sum.elim_inr]
  let v := m.comp p
  have o := a.onMap v
  have lib := l.onMap v
  have wr := ((Num.const 2).add lib.slots.big).pow lib.slots
  have fs := lib.templates.mul wr
  have js := (hr.onMap v).big.mul o.rows.word
  have f := cj.right (js.mul fs)
  have w' := hw.onMap p
  let E (x : Z) (y : Fin (r (v x)) × Word (P (v x)).l) :=
    Emit.recover (P (v x)).addr (s (p x) y.1).2.2.1 (fun i z => d (p x) (y.1,i,z)) y.2
  have get : ∀ {W} (q : Map W Z) (y : ∀ u, Fin (r (v (q u))) × Word (P (v (q u))).l),
      Idx W y → Series W (fun u => w (p (q u))) (fun u => E (q u) (y u)) := by
    intro W q y cy
    let h := v.comp q
    have o' := a.onMap h
    have b := cy.left o'.rows.word
    have lim := o'.rows.word.count ((size.onMap h).mono
      fun x => Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (y x).1.isLt))
    have t' := (cs.onMap (p.comp q)).get (o'.trial (hb.onMap h)) (b.index (hr.onMap h))
    have bins := ((t'.right (o'.dim.word.mul o'.tape)).right o'.tape).left o'.seed
    apply o'.recover (hw.onMap (p.comp q)) lim bins (cy.right o'.rows.word)
      (v := fun x j => d (p (q x)) ((y x).1,j))
    intro A t i ci; exact g (p.comp (q.comp t)) _ ((b.onMap t).pair ci (o'.pos.onMap t))
  refine Build.gate ?_ w' .mul ?_
  · exact Build.parity w' o.dim (get (Map.id Z) _ (f.left fs)) (hz.onMap p)
  apply Build.table lib w' ((f.right fs).left wr)
  apply Series.wire w' o.dim lib.slots _ ((f.right fs).right wr) (hz.onMap p)
  exact Series.union w' (lib.slots.div (ht.onMap v).big) js (cj.left (js.mul fs)) get
end DNF.Uniform
