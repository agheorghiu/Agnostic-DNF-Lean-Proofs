import DNF.UniformBuild
import DNF.UniformSite

/-! Uniform bucket recovery expressions. A transform is generated
only when a candidate refers to an actual repetition. -/
namespace DNF.Uniform
open Restriction Bucket Emit
variable {X : Domain} {w n k l t : X → ℕ} {P : ∀ x, Plan (n x)}

theorem Build.coeff {a : ∀ x, Word (l x)} {v : ∀ x, Word (l x) → Code}
    (hw : Count X w) (hl : Count X l) (hs : Count X (fun x => 2^l x))
    (c : Idx X a) (g : Series X w v) :
    Build X w (fun x => coefficient (v x) (a x)) := by
  unfold coefficient
  apply Build.gate _ hw .div (.num hs.big)
  apply Build.sum hw hs
  intro Y r i ci
  have p := hl.onMap r
  have d := hw.onMap r
  exact (g r i ci).gate d .mul (Build.parity d p (Series.flag (c.onMap r) p) (Series.flag ci p))

theorem BucketData.recover {u : ∀ x, Bins (n x) (P x).q} {a : ∀ x, Word (P x).l}
    {v : ∀ x, Position (P x) → Code} (p : BucketData X P) (hw : Count X w)
    (hs : Count X (fun x => 2^(P x).l)) (b : Idx X u) (c : Idx X a) (g : Series X w v) :
    Series X w (fun x => Emit.recover (P x).addr (u x) (fun i z => v x (i,z)) (a x)) := by
  let f (x : X) (i : Index (P x).q (P x).d) :=
    Emit.coefficient (fun z => v x (i,z)) (a x)
  have e : Series X w f := by
    intro Y r i ci
    apply Build.coeff (hw.onMap r) (p.rows.onMap r) (hs.onMap r) (c.onMap r)
    intro Z t j cj
    exact g (r.comp t) _ ((ci.onMap t).pair cj (p.rows.word.onMap (r.comp t)))
  have z : Series X w (fun x i => Code.gate .lt (.gate .mul (f x i) (f x none)) (.num 0)) :=
    fun ⦃_⦄ r i h => ((e r i h).gate (hw.onMap r) .mul (e r _ (.none _))).gate
      (hw.onMap r) .lt (.lit _)
  intro Y r j cj
  have m := (b.onMap r).get (p.bins.onMap r) (cj.index (p.dim.onMap r))
  have d := p.digits.onMap r
  have s := d.big.succ
  have q := hw.onMap r
  apply Build.gate (z r _ (m.pair (.none _) s).some) q .mul
  apply Build.equal q d _ (p.addr r j cj)
  intro Z t i ci
  exact z (r.comp t) _ ((m.onMap t).pair ci.some (s.onMap t)).some

theorem Series.ranked {a : ∀ x, Fin (k x)} {b : ∀ x, Fin (n x)}
    {v : ∀ x, Fin (n x) → Code} (hw : Count X w) (hn : Count X n)
    (g : Series X w v) (i : Idx X a) (j : Idx X b) :
    Build X w (fun x => Emit.ranked (v x) (a x) (b x)) := by
  unfold Emit.ranked both
  apply Build.gate (g.atIndex j) hw .mul
  apply Build.gate _ hw .eq (.num i.val)
  apply Build.sum hw hn
  intro Y r u c
  apply Build.gate (g r u c) (hw.onMap r) .mul
  exact Build.flag ((c.val.lt (j.val.onMap r)).iff (q := fun y => u y < b (r y)) fun _ => Iff.rfl).dec

theorem Series.wire {v z : ∀ x, Fin (n x) → Code} {a : ∀ x, Local.Wire (k x) (k x)}
    (hw : Count X w) (hn : Count X n) (hk : Count X k) (g : Series X w v)
    (h : Idx X a) (b : Series X w z) :
    Series X w (fun x => Emit.wire (v x) (a x) (z x)) := by
  intro Y r i c
  have f := (h.onMap r).get (((Num.const 2).add hk.big).onMap r) (c.index (hk.onMap r))
  unfold Emit.wire Build
  apply Fast.bySum f (Num.const 2)
  · intro Z t j cj e; simp only [e,Sum.elim_inl]; exact Build.flag cj
  intro Z t j cj e
  simp only [e,Sum.elim_inr]
  let u := r.comp t
  apply Build.any (hw.onMap u) (hn.onMap u)
  intro A s m cm
  let y := u.comp s
  exact (Series.ranked (hw.onMap y) (hn.onMap y) (g.onMap y) (cj.onMap s) cm).gate
    (hw.onMap y) .mul (b y m cm)

theorem Series.union {J : X → Type} [∀ x, Numbered (J x)] {a : ∀ x, Fin (t x) → Option (J x)}
    {e : ∀ x, J x → Fin (n x) → Code} (hw : Count X w) (ht : Count X t) (d : Rad X J)
    (h : Idx X a) (g : ∀ {Y} (r : Map Y X) (j : ∀ y, J (r y)), Idx Y j →
      Series Y (fun y => w (r y)) (fun y => e (r y) (j y))) :
    Series X w (fun x => Emit.union (e x) (a x)) := by
  intro Y r i ci
  apply Build.any (hw.onMap r) (ht.onMap r)
  intro Z s j cj
  let u := r.comp s
  have v := (h.onMap u).get (d.succ.onMap u) (cj.index (ht.onMap u))
  unfold Build
  apply Fast.byOpt v
  · intro A p b; dsimp only [u,Map.comp] at b; simp only [b,Option.elim_none]; exact Build.lit 0
  intro A p l cl b; dsimp only [u,Map.comp] at b; simp only [b,Option.elim_some]
  exact (g (u.comp p) l cl).atIndex (ci.onMap (s.comp p))
end DNF.Uniform
