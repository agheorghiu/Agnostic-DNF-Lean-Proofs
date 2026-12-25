import DNF.UniformJudge

/-! Uniform preparation and specialization of a batch. A row of
responses is accessed by its rank in the original, undeduplicated
query string. Repeated points share the least matching column. -/
namespace DNF.Uniform
open Restriction Run Hardware Oracle
variable {X Y : Domain} {n R w J K N : X → ℕ}
  {I S C : X → Type} [∀ x, Numbered (I x)] [∀ x, Numbered (S x)] [∀ x, Numbered (C x)]

def Produces (X : Domain) {n : X → ℕ} (v : ∀ x, Word (n x) → Bool) :=
  ∃ a : X → Predictor, Generates X a ∧ Poly X (fun x => (a x).size) ∧
    ∀ x u, Hardware.predict (a x) u = v x u

structure Trains (X : Domain) {n : X → ℕ} (d : ∀ x, Run.Learner (n x)) : Prop where
  dim : Count X n
  coins : Count X (fun x => (d x).coins)
  queries : Count X (fun x => (d x).queries)
  sites : Sites X (fun x z => ((d x).prepare z).1)
  fit : ∀ {Y} (r : Map Y X) {z : ∀ y, Word (d (r y)).coins}
    {a : ∀ y, Word (d (r y)).queries}, Idx Y z → Idx Y a →
      Produces Y (fun y => ((d (r y)).prepare (z y)).2 (a y))

theorem PoolData.produces {p : ∀ x, Emit.Pool (n x)} {v : ∀ x, Word (n x) → Bool}
    (h : PoolData X p R) (g : ∀ x u, Emit.Good (Emit.Input u) (R x) 102
      (p x).winner (Emit.bit (v x u))) : Produces X v := by
  refine ⟨_,(h.codes.atIndex h.winner).chip,h.size _,fun x u => ?_⟩
  letI : Fact (4 ≤ R x) := ⟨h.bound x⟩
  exact chipExact (g x u)

structure Batch (X : Domain) {n : X → ℕ} {S I : X → Type}
    [∀ x, Numbered (S x)] [∀ x, Numbered (I x)] (J K N : X → ℕ)
    (a : ∀ x, S x → I x → Word (n x)) : Prop where
  dim : Count X n
  seeds : Rad X S
  width : Len X I
  copies : Count X J
  reads : Count X K
  tests : Count X N
  addr : Sites X a

variable {a : ∀ x, S x → I x → Word (n x)}
  {t : ∀ x, Fin (J x) → S x} {v : ∀ x, Fin (J x) → Fin (K x) → I x → Bool}

def Answers (X : Domain) {I : X → Type} [∀ x, Numbered (I x)] {J K : X → ℕ}
    (v : ∀ x, Fin (J x) → Fin (K x) → I x → Bool) :=
  ∀ ⦃Y⦄ (r : Map Y X) {i : ∀ y, Fin (J (r y))} {j : ∀ y, Fin (K (r y))} {k : ∀ y, I (r y)},
    Idx Y i → Idx Y j → Idx Y k → Idx Y (fun y => v (r y) (i y) (j y) (k y))

theorem Answers.onMap (h : Answers X v) (r : Map Y X) : Answers Y (fun y => v (r y)) :=
  fun ⦃_⦄ q => h (r.comp q)

namespace Batch
theorem entry {n N : ℕ} {C : Type} [Numbered C] [Nonempty C] (v : C → Emit.Code)
    (u : Fin N → Word n × Bool) (i : Fin (Numbered.size C)) :
    v (Numbered.code.symm i) = (Emit.Pool.make v u).candidate i := by
  simp [Emit.Pool.candidate,Emit.Pool.make]

theorem onMap (h : Batch X J K N a) (r : Map Y X) :
    Batch Y (fun y => J (r y)) (fun y => K (r y)) (fun y => N (r y)) (fun y => a (r y)) :=
  ⟨h.dim.onMap r,h.seeds.onMap r,h.width.onMap r,h.copies.onMap r,h.reads.onMap r,
    h.tests.onMap r,h.addr.onMap r⟩
theorem coins (h : Batch X J K N a) :
    Rad X (fun x => Seed (S x) (n x) (J x) (N x)) :=
  (h.seeds.pow h.copies).mul (h.dim.word.pow h.tests)
theorem trainSize (h : Batch X J K N a) :
    Len X (fun x => Fin (J x) × Fin (K x) × I x) := h.copies.mul (h.reads.mul h.width)
theorem size (h : Batch X J K N a) :
    Len X (fun x => Positions (I x) (J x) (K x) (N x)) := h.trainSize.add h.tests

theorem address (h : Batch X J K N a) :
    Sites X (fun x => addresses (J := J x) (K := K x) (N := N x) (a x)) := by
  intro Y r z j c d
  have g := h.onMap r
  have b := g.dim.word.pow g.tests
  apply Idx.ofCode g.dim.word
  unfold addresses
  apply Fast.bySum d g.trainSize.big
  · intro Z q i ci e
    simp only [e,Sum.elim_inl]
    have s := g.onMap q
    have l := s.reads.big.mul s.width.big
    exact (g.addr q _ _ (((c.left b).onMap q).get s.seeds
      ((ci.left l).index s.copies)) ((ci.right l).right s.width.big)).codeFast
  intro Z q i ci e; simp only [e,Sum.elim_inr]
  exact (((c.right b).onMap q).get (g.dim.word.onMap q) (ci.index (g.tests.onMap q))).codeFast

theorem rep (h : Batch X J K N a) {s : ∀ x, S x} {j : ∀ x, I x} (c : Idx X s) (d : Idx X j) :
    Idx X (fun x => representative (a x (s x)) (j x)) := by
  apply Idx.binaryMin (p := fun x i => a x (s x) i = a x (s x) (j x)) h.width
  intro Y r i ci
  exact (h.addr r _ _ (c.onMap r) ci).equal (h.addr r _ _ (c.onMap r) (d.onMap r))

theorem column (h : Batch X J K N a) (hw : Count X w) (c : Idx X t) (d : Answers X v)
    {i : ∀ x, Fin (J x)} (ci : Idx X i) :
    Series X w (fun x => Emit.column (a x (t x (i x))) (v x (i x))) := by
  intro Y r j cj
  have g := h.onMap r
  have b := g.rep ((c.get h.seeds (ci.index h.copies)).onMap r) cj
  unfold Emit.column
  apply Build.gate _ (hw.onMap r) .div (.num g.reads.big)
  apply Build.sum (hw.onMap r) g.reads
  intro Z q k ck
  let u := r.comp q
  exact (Build.flag (d u (ci.onMap u) ck (b.onMap q))).mux (hw.onMap u)
    (.lit 1) ((Build.lit 1).unary (hw.onMap u) .neg)

variable [∀ x, Nonempty (S x)] [∀ x, Nonempty (C x)]
  {f : ∀ x, Classifiers (S x) (I x) (C x) (n x) (J x)}
  {e : ∀ x, Emit.Emitters (S x) (I x) (C x) (J x) (K x)}

set_option maxHeartbeats 900000 in
theorem train (h : Batch X J K N a) (s : Len X C) (u : Count X R) (b : ∀ x, 4 ≤ R x)
    (ok : ∀ x, Emit.Outputs (R x) _ (Emit.train (a x) (f x) (e x) (N x)))
    (g : ∀ {Y} (r : Map Y X) {t : ∀ y, Fin (J (r y)) → S (r y)}
      {v : ∀ y, Fin (J (r y)) → Fin (K (r y)) → I (r y) → Bool},
      Idx Y t → Answers Y v →
        Series Y (fun y => precision (R (r y))) (fun y => e (r y) (t y) (v y))) :
    Trains X (fun x => Run.assemble (J x) (K x) (N x) (a x) (f x)) := by
  refine ⟨h.dim,h.coins.clog,h.size,?_,?_⟩
  · intro Y r z i c d
    simp only [Run.assemble,cache_eq,Function.comp_apply]
    exact h.address r _ _ (.sample (h.coins.onMap r) c) (.decode d.val)
  intro Y r z y c d
  have o := h.onMap r
  have m := Idx.sample o.coins c
  have t := m.left (o.dim.word.pow o.tests)
  have v := m.right (o.dim.word.pow o.tests)
  let rows := fun j (a : Fin (J (r j))) (b : Fin (K (r j))) (i : I (r j)) =>
    y j (Numbered.code (I := Positions (I (r j)) (J (r j)) (K (r j)) (N (r j))) (.inl (a,b,i)))
  have ans : Answers Y rows := by
    intro Z q i j k ci cj ck
    have l := o.onMap q
    have a := ci.pair (cj.pair ck l.width.big) (l.reads.big.mul l.width.big)
    exact (d.onMap q).read (a.small l.trainSize)
  have codes := g r t ans
  let p (j : Y) := Emit.train (a (r j)) (f (r j)) (e (r j)) (N (r j)) (z j) (y j)
  have data : PoolData Y p (fun j => R (r j)) := by
    refine ⟨o.dim,u.onMap r,s.onMap r,o.tests,fun j => (ok _ (z j) (y j)).1,fun _ => b _,?_,?_⟩
    · intro Z q i ci
      apply (codes q _ (.decode (j := i) ci.val)).eq
      intro j; exact entry _ _ (i j)
    intro Z q i ci
    have l := o.onMap q
    have k := (v.onMap q).get l.dim.word (ci.index l.tests)
    exact k.pair ((d.onMap q).read ((ci.inr l.trainSize.big).small l.size)) (Num.const 2)
  exact data.produces fun j => (ok _ (z j) (y j)).2
end Batch
end DNF.Uniform
