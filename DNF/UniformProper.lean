import DNF.UniformBatch

/-! Proper parity candidates. Generate the recovered support bits
using checked bucket expressions. Search the empty word and all
one-coordinate extensions when the candidate index is absent. -/
namespace DNF.Uniform
open Restriction Run Bucket
variable {X Y : Domain} {n r R J m N a : X → ℕ} {I : X → Type} [∀ x, Numbered (I x)]
  {v : ∀ x, I x → Word (n x)}

theorem Idx.support {u : ∀ x, Word (n x)} (c : Idx X u) (s : Count X n) :
    Count X (fun x => (Bucket.support (u x)).card) := by
  apply Count.card (I := fun x => Fin (n x)) s
  intro Y f i ci
  exact ((c.onMap f).read (ci.index (s.onMap f))).bool.iff fun _ => by simp [Bucket.support]

theorem Sites.neighbor {j : ∀ x, Option (I x × Fin (n x))} (s : Count X n)
    (h : ∀ ⦃Y⦄ (f : Map Y X) (i : ∀ y, I (f y)), Idx Y i →
      Idx Y (fun y => v (f y) (i y))) (c : Idx X j) :
    Idx X (fun x => Run.neighbor (v x) (j x)) := by
  apply Idx.ofCode s.word
  apply Fast.byOpt c
  · intro Y f e; simp only [e,Run.neighbor]
    exact (Idx.make (s.onMap f) (Num.const 2) fun _ _ _ => Idx.bit false).codeFast
  intro Y f i ci e
  have k (y) : j (f y) = some ((i y).1,(i y).2) := e y
  simp only [k,Run.neighbor]
  have d := s.onMap f
  exact ((h f _ (ci.left d.big)).update d (Num.const 2) (ci.right d.big) (.bit true)).codeFast

theorem Sites.candidate [∀ x, Fintype (I x)] {j : ∀ x, Option (I x)} (s : Count X n)
    (t : Len X I) (b : Num X r)
    (h : ∀ ⦃Y⦄ (f : Map Y X) (i : ∀ y, I (f y)), Idx Y i →
      Idx Y (fun y => v (f y) (i y))) (c : Idx X j) :
    Idx X (fun x => Run.candidate (r x) (v x) (j x)) := by
  have a : Idx X (fun x => minimum (reject (r x) (v x))) := by
    simp only [minimum,cache_eq,reject]
    apply Idx.binaryMin (I := fun x => Option (I x × Fin (n x))) (t.mul s).succ
    intro Y f i ci
    have d := s.onMap f
    have u := Sites.neighbor (v := fun y => v (f y)) d
      (fun ⦃_⦄ q => h (f.comp q)) ci
    apply ((u.support d).big.le (b.onMap f)).and
    apply Test.not
    apply Test.existsIdx (t.onMap f)
    intro Z q k ck; exact (h (f.comp q) k ck).equal (u.onMap q)
  have w : Idx X (fun x => (j x).elim (Run.neighbor (v x) (minimum (reject (r x) (v x))))
      (v x)) := by
    apply Idx.ofCode s.word
    apply Fast.byOpt c
    · intro Y f e; simp only [e,Option.elim_none]; exact ((Sites.neighbor s h a).onMap f).codeFast
    intro Y f i ci e; simp only [e,Option.elim_some]; exact (h f i ci).codeFast
  exact Idx.ite ((w.support s).big.le b) w
    (Idx.make s (Num.const 2) fun _ _ _ => Idx.bit false)

private theorem square {r : ℕ} (_h : 4 ≤ r) : r ≤ r^2 :=
  Nat.le_self_pow (by decide) _

theorem readSupport {P : ∀ x, Plan (n x)} {b : ∀ x, Bins (n x) (P x).q}
    {u : ∀ x, Word (P x).l} {d : ∀ x, Position (P x) → Emit.Code}
    {y : ∀ x, Position (P x) → ℚ}
    (s : BucketData X P) (w : Count X R) (hr : ∀ x, 4 ≤ R x)
    (hd : ∀ x, (P x).d ≤ R x) (hl : ∀ x, 2^(P x).l ≤ R x)
    (cb : Idx X b) (cu : Idx X u) (g : Series X (fun x => precision (R x^2)) d)
    (ok : ∀ x i, Emit.Good (Emit.Input (fun _ : Fin (n x) => false)) (R x^2) 4
      (d x i) (y x i)) :
    Idx X (fun x => Run.recover (P x).addr (b x) (fun j z => y x (j,z)) (u x)) := by
  let zero (x : X) : Word (n x) := fun _ => false
  let f (x : X) := Emit.recover (P x).addr (b x) (fun j z => d x (j,z)) (u x)
  have good (x : X) : Emit.Bits (Emit.Input (zero x)) (R x^2) 17 (f x)
      (Run.recover (P x).addr (b x) (fun j z => y x (j,z)) (u x)) := by
    letI : Fact (4 ≤ R x^2) := ⟨(hr x).trans (square (hr x))⟩
    exact Emit.recover_ok _ _ ((hd x).trans (square (hr x))) ((hl x).trans (square (hr x)))
      (fun i z => ok x (i,z)) _
  have a := s.recover (w.pow 2).prec (s.rows.word.count (w.bound.mono hl)) cb cu g
  have c : Idx X zero := Idx.make s.dim (Num.const 2) fun _ _ _ => Idx.bit false
  apply Idx.make s.dim (Num.const 2)
  intro Y q i ci
  have l (z : Y) := good (q z) (i z)
  have h (z : Y) := (hr (q z)).trans (square (hr (q z)))
  letI : ∀ z, Fact (4 ≤ R (q z)^2) := fun z => ⟨h z⟩
  have sz := chipBound (e := fun z => f (q z) (i z)) ((w.pow 2).onMap q)
    (fun z => ((l z).up (by decide : 17 ≤ 102)).2)
  exact ((a q i (.fin ci.big)).chip.predict sz (s.dim.onMap q) (c.onMap q)).eq
    fun z => chipExact ((l z).up (by decide))

variable {P : ∀ x, Plan (n x)}
set_option maxHeartbeats 2600000 in
theorem properBatch (s : BucketData X P) (w : Count X R) (hr : ∀ x, 4 ≤ R x)
    (hn : ∀ x, n x ≤ R x) (hd : ∀ x, (P x).d ≤ R x) (hl : ∀ x, 2^(P x).l ≤ R x)
    (hm : ∀ x, m x^2 ≤ R x) (m' : Count X m) (j : Count X J) (u : Count X N)
    (t : Count X a) (b : Num X r) (q : Poly X (fun x => a x*Numbered.size (Position (P x))))
    {signed : X → Bool} (sign : Idx X signed) :
    Trains X (fun x => Run.properBatch (P x) (signed x) (r x) (a x) (m x) (J x) (N x)) := by
  have batch : Batch X J (fun x => m x^2) N (fun x => (Run.parities (P x) (a x)).addr) :=
    ⟨s.dim,s.tape.pow t,(t.big.mul s.pos).count q,j,m'.pow 2,u,s.paritySites t⟩
  have keys : Len X (fun x => Keys (J x) (a x) (P x).l) :=
    j.mul (t.mul (s.rows.word.count (w.bound.mono hl)))
  refine batch.train (C := fun x => Option (Keys (J x) (a x) (P x).l) × Bool)
    (f := fun x v d i => parityBit (signed x) i.2 (Run.candidate (r x) (supports (P x) v d) i.1))
    (e := fun x v y i =>
      let d := cache fun j => Run.table ((Run.parities (P x) (a x)).addr (v j)) (y j)
      let k := Run.candidate (r x) (supports (P x) v d) i.1
      let c := Emit.parity (Emit.flag ∘ k) (Emit.load .input)
      Emit.classify (if signed x && i.2 then Emit.unary .neg c else c))
    (keys.succ.mul (.const 2)) w hr ?_ ?_
  · intro x
    letI : Fact (4 ≤ R x) := ⟨hr x⟩
    exact Emit.proper_ok (hn x) (P x) (signed x) (r x) (a x) (m x) (J x) (N x)
  intro Y p v y cv cy Z f i ci
  simp only [cache_eq]
  let g := p.comp f
  have hw := w.prec.onMap g
  have sn := s.dim.onMap g
  apply Build.gate (Build.lit 0) hw .le
  have sb := ((sign.onMap g).bool.and (ci.right (Num.const 2)).bool).iff
    (q := fun z => (signed (g z) && (i z).2) = true) fun _ => by simp
  suffices cg : Idx Z (fun z => Run.candidate (r (g z))
      (supports (P (g z)) (v (f z)) (fun j =>
        Run.table ((Run.parities (P (g z)) (a (g z))).addr (v (f z) j)) (y (f z) j))) (i z).1) by
    have c := Build.parity hw sn (Series.flag cg sn) (Series.load .input sn)
    exact Build.ite sb (c.unary hw .neg) c
  apply Sites.candidate sn (keys.onMap g) (b.onMap g) _ (ci.left (Num.const 2))
  intro W l k ck
  let e := f.comp l
  let o := g.comp l
  have data := s.onMap o
  have z := t.onMap o
  have sc := z.big.mul data.rows.word
  have cj := ck.left sc
  have ca := (ck.right sc).left data.rows.word
  have cz := (ck.right sc).right data.rows.word
  have c := ((cv.onMap e).get (data.tape.pow z) (cj.index (j.onMap o))).get data.tape (ca.index z)
  have h := (batch.onMap o).column ((w.pow 2).prec.onMap o) (cv.onMap e) (cy.onMap e) cj
  simp only [supports,cache_eq]
  let d (x : W) (i : Position (P (o x))) :=
    Emit.column ((Run.parities (P (o x)) (a (o x))).addr (v (e x) (k x).1))
      (y (e x) (k x).1) ((k x).2.1,i)
  refine readSupport (d := d) (y := fun x i =>
    Run.table ((Run.parities (P (o x)) (a (o x))).addr (v (e x) (k x).1))
      (y (e x) (k x).1) ((k x).2.1,i))
    data (w.onMap o) (fun _ => hr _) (fun _ => hd _) (fun _ => hl _)
    (c.left data.seed) cz ?_ ?_
  · intro A l' i ci
    exact h l' _ ((ca.onMap l').pair ci (data.pos.onMap l'))
  intro x i
  letI : Fact (4 ≤ R (o x)) := ⟨hr _⟩
  letI : Fact (4 ≤ R (o x)^2) := ⟨(hr _).trans (square (hr _))⟩
  have t := Emit.column_ok (hm (o x))
    ((Run.parities (P (o x)) (a (o x))).addr (v (e x) (k x).1)) (y (e x) (k x).1)
    (Emit.Input (fun _ : Fin (n (o x)) => false)) ((k x).2.1,i)
  exact ⟨t.1,by rw [← pow_mul]; exact t.2,(Emit.column_ok ((hm (o x)).trans (square (hr _)))
    ((Run.parities (P (o x)) (a (o x))).addr (v (e x) (k x).1)) (y (e x) (k x).1)
    (Emit.Input (fun _ : Fin (n (o x)) => false)) ((k x).2.1,i)).3⟩
end DNF.Uniform
