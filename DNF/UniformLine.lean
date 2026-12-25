import DNF.UniformLoop
import DNF.UniformRatio

/-! From line parameters to a uniform program for site access and a
uniform generator for the expression at an entire grid node. -/
namespace DNF.Uniform
open Restriction Run Run.Finder Update.Search Emit
variable {X Y : Domain} {n k t l N T w : X → ℕ} {P S I : X → Type}
  [∀ x, Numbered (P x)] [∀ x, Numbered (S x)] [∀ x, Numbered (I x)]
  {a : ∀ x, Finder (n x) (S x) (P x) (I x)}
  {p : ∀ x, Emit.Search (n x) (S x) (P x) (I x)}

theorem BucketData.plan {θ : X → ℚ} (s : Count X n) (c : Num X t) (g : Ratio X θ) :
    BucketData X (fun x => Run.plan (n x) (t x) (θ x)) := by
  refine ⟨s,c.bins,s.big.digits,s.big.rank c g,?_⟩
  intro Y r i ci
  apply Idx.make (s.big.digits.onMap r) (Num.const 2)
  intro Z u j cj
  exact Idx.ofBool ((ci.val.onMap u).testBit cj)

structure LineData (X : Domain) {n : X → ℕ} (v : ∀ x, Lines (n x))
    (f : ∀ x, Emit.Line (n x) (v x).run.coins) : Prop where
  dim : Count X n
  width : Count X (fun x => (v x).width)
  coins : Count X (fun x => (v x).run.coins)
  site : Sites X (fun x => (v x).run.site)
  code : ∀ {Y} (r : Map Y X) {w : Y → ℕ} {s : ∀ y, Word (v (r y)).run.coins}
    {z : ∀ y, Fin (n (r y)) → Code}, Count Y w → Idx Y s → Series Y w z →
      Build Y w (fun y => f (r y) (s y) (z y))

theorem LineData.onMap {v : ∀ x, Lines (n x)} {f : ∀ x, Emit.Line (n x) (v x).run.coins}
    (h : LineData X v f) (r : Map Y X) : LineData Y (fun y => v (r y)) (fun y => f (r y)) :=
  ⟨h.dim.onMap r,h.width.onMap r,h.coins.onMap r,h.site.onMap r,fun t => h.code (r.comp t)⟩

section
variable [∀ x, Fintype (P x)] [∀ x, Nonempty (S x)] [∀ x, Nonempty (I x)]
  {γ η : X → ℚ} {g : X → Code}

theorem Layout.line
    (h : Layout X a p (fun x => Schedule.checks (γ x) (Schedule.slack (γ x) (η x))
      (Numbered.size (I x))))
    (ht : Count X (fun x => Schedule.rounds (γ x)))
    (hg : ∀ {Y} (r : Map Y X) {w : Y → ℕ}, Count Y w → Build Y w (fun y => g (r y))) :
    LineData X (fun x => (a x).build (γ x) (η x))
      (fun x => Emit.build (a x) (p x) (g x) (γ x) (η x)) := by
  let size := fun x => Schedule.checks (γ x) (Schedule.slack (γ x) (η x)) (Numbered.size (I x))
  let slots := fun x => Slot (P x) (size x) (Schedule.rounds (γ x))
  have len : Count X (fun x => Fintype.card (slots x)) :=
    (h.slot ht).eq fun _ => Numbered.count _
  have rad := h.stage.pow ht
  refine ⟨h.dim,len,rad.clog,?_,?_⟩
  · intro Y r s i c d
    have e : Idx Y (fun y => (Numbered.fin (slots (r y))).symm (i y)) :=
      Idx.decode (j := fun y => Fin.cast (Numbered.count _).symm (i y)) d.val
    exact (h.onMap r).site (ht.onMap r) (.sample (rad.onMap r) c) e
  intro Y r w s z cw cs cz
  apply (h.onMap r).loop cw (ht.onMap r) (hg r cw) cz (.sample (rad.onMap r) cs)
  intro Z t i ci
  exact Build.load .data (i := fun x => Numbered.fin (slots (r (t x))) (i x))
    (Idx.fin ci.val) (len.onMap (r.comp t))
end

theorem parityLine (s : Count X n) (u : Num X t) (e : Count X l)
    (c : Poly X (fun x => (Schedule.parityLine (n x) (t x) (l x)).candidates))
    (q : Poly X (fun x => (Schedule.parityLine (n x) (t x) (l x)).length)) :
    LineData X (fun x => Run.parity (n x) (t x) (l x))
      (fun x => engine (n x) (.parities (t x) (l x))) := by
  have g := e.tol.div (Ratio.const 2)
  have z := g.slack e.tol
  have r := g.searches z
  have a := BucketData.plan s u g
  have v := (r.big.mul a.rows.word).succ.count c
  let m := fun x => Schedule.parityLine (n x) (t x) (l x)
  have pos (x) : 1 ≤ (m x).length :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_right _ (Nat.succ_pos _))
  have b := g.rounds.count (q.mono fun x => (Traversal.stages (m x) (pos x)).1)
  have d := (g.checks z v.big).count (q.mono fun x => (Traversal.stages (m x) (pos x)).2.1)
  have j := (r.big.mul a.pos).count (q.mono fun x => (Traversal.stages (m x) (pos x)).2.2)
  refine Layout.line (g := fun x => half (l x)) (γ := fun x => Schedule.tol (l x)/2)
    (η := fun x => Schedule.tol (l x)) (a := fun x => Run.parities _ _)
    (p := fun x => Emit.parities _ _) ?_ b ?_
  · exact ⟨s,d,j,a.tape.pow r,v,a.paritySites r,a.parities r (c.mono fun _ => Nat.le_succ _)⟩
  intro Y f w hw
  exact ((Build.lit 1).gate hw .div (.num (e.word.onMap f))).gate hw .div (.lit 2)

set_option maxHeartbeats 900000 in
theorem localLine (h : Library X n k) (e : Count X l)
    (c : Poly X (fun x => (Schedule.localLine (n x) (k x) (l x)).candidates))
    (q : Poly X (fun x => (Schedule.localLine (n x) (k x) (l x)).length)) :
    LineData X (fun x => Run.localLine (n x) (k x) (l x))
      (fun x => engine (n x) (.tests (k x) (l x))) := by
  have s := h.slots
  have g := e.step
  have z := g.slack e.tol
  have t := s.batch e
  have a := BucketData.plan h.dim t.big e.cut
  let m := fun x => Schedule.localLine (n x) (k x) (l x)
  have pos (x) : 1 ≤ (m x).length :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_right _ (Nat.succ_pos _))
  have y := q.mono (fun x => (Traversal.stages (m x) (pos x)).2.2)
  have r := (s.tries e).count (y.mono fun _ =>
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)))
  have b := g.rounds.count (q.mono fun x => (Traversal.stages (m x) (pos x)).1)
  have j := (r.big.mul a.pos).count y
  have w := ((Num.const 2).add s.big).pow s
  have d := r.big.mul a.rows.word
  have v := ((((Num.const 2).mul e.denom).succ.succ).add
    ((d.succ.pow (s.div t.big)).mul (d.mul (h.templates.mul w)))).count c
  have u := (g.checks z v.big).count (q.mono fun x => (Traversal.stages (m x) (pos x)).2.1)
  letI : ∀ x, Nonempty (Local.Index (Naming.Templates (k x))
      (plan (n x) (Local.batch (k x) (l x)) (Schedule.cut (l x))) (k x)
      (Local.batch (k x) (l x)) (Schedule.tries (k x) (l x)) (Local.denom (l x))) :=
    fun _ => ⟨.inl none⟩
  refine Layout.line (g := fun x => Emit.step (l x)) (γ := fun x => Schedule.step (l x))
    (η := fun x => Schedule.tol (l x)) (a := fun x => Run.descriptions _ _ _ _ _ _)
    (p := fun x => Emit.descriptions _ _ _ _ _ _) ?_ b ?_
  · refine ⟨h.dim,u,j,(a.trial s.colors).pow r,v,a.testSites r s.colors _ _ _,
      a.tests r s.colors h t e.denom (y.mono ?_)⟩
    exact fun _ => Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  intro Y f w hw
  exact (Build.lit 1).gate hw .div (.num (e.denom.onMap f))
end DNF.Uniform
