import DNF.UniformScore

/-! Assemble a residual loop from the end towards the beginning. The
already assembled suffix is a single pointer in the induction invariant. -/
namespace DNF.Uniform
open Restriction Run Run.Finder Update.Search Emit
variable {X : Domain} {n N T w : X → ℕ} {P S I : X → Type}
  [∀ x, Numbered (P x)] [∀ x, Numbered (S x)] [∀ x, Numbered (I x)]
  {a : ∀ x, Finder (n x) (S x) (P x) (I x)}
  {p : ∀ x, Emit.Search (n x) (S x) (P x) (I x)}
  {g : X → Code} {z : ∀ x, Fin (n x) → Code}

namespace Layout
set_option maxHeartbeats 1200000 in
theorem wrap {s : ∀ x, Roll (S x) (n x) (N x) (T x+1)}
    {d : ∀ x, Slot (P x) (N x) (T x+1) → Code}
    {u : ∀ x, Option (Slot (P x) (N x) (T x+1)) → Code}
    (h : Layout X a p N) (hw : Count X w) (ht : Count X T)
    (hg : Build X w g) (hz : Series X w z) (cs : Idx X s) (hd : Series X w d)
    (hu : Series X w u)
    (prev : Build X w (fun x => Emit.loop (a x) (p x) (g x) (z x)
      (Fin.tail (s x)) (d x ∘ rest) (load .state))) :
    Build X w (fun x => Emit.loop (a x) (p x) (g x) (z x) (s x) (d x) (u x)) := by
  let y (x : X) (j : Pos (P x) (N x)) := Code.gate .div
    (.gate .sub (d x (0,j)) (u x (some (0,j)))) (.num 2)
  have zero : Idx X (fun x => (0 : Fin (T x+1))) := .zero
  have sy : Series X w y := by
    intro Y r j cj
    have i := (zero.onMap r).pair cj (h.pos.big.onMap r)
    exact ((hd r _ i).gate (hw.onMap r) .sub (hu r _ i.some)).gate (hw.onMap r) .div (.lit _)
  have sv := cs.get (j := fun _ => 0) h.stage (.const 0)
  have scores := h.estimates hw sv sy (u := fun x j => u x (some (0,.inr j)))
    (fun ⦃_⦄ r _ i => hu r _ ((zero.onMap r).pair (i.inr (h.sites.big.onMap r))
      (h.pos.big.onMap r)).some)
  have winner := Series.choose hw h.candidates
    (v := fun x i => unary .neg (unary .abs (Code.gate .div
      (Emit.sum fun j => Code.gate .mul (y x (.inr j)) (p x (s x 0).1 (y x ∘ Sum.inl)
        i (flag ∘ (s x 0).2 j) (u x (some (0,.inr j))))) (.num (N x)))))
    (fun ⦃_⦄ r i c => ((scores r i c).unary (hw.onMap r) .abs).unary (hw.onMap r) .neg)
  have score := Build.pick hw h.candidates winner scores
  have stop := (score.unary hw .abs).gate hw .lt
    (((Build.lit 3).gate hw .mul hg).gate hw .div (.lit 4))
  simp only [Emit.loop,cache_eq]
  apply Build.mux stop hw (hu.atIndex (.none _))
  apply Build.bind .state (h.slot ht).succ _ prev
  intro Y r j cj
  have b := hu r _ ((h.onMap r).restIndex cj (ht.onMap r))
  have q := (h.onMap r).atPoint (ht.onMap r) ((cs.tail h.stage ht).onMap r) (hz.onMap r) cj
  have f := hw.onMap r
  have k := (hg.onMap r).gate f .mul ((score.onMap r).unary f .sign)
  apply Build.unary _ f .clip
  apply b.gate f .add
  apply k.gate f .mul
  apply Build.pick f (h.candidates.onMap r) (winner.onMap r)
  intro Z t i ci
  let m := r.comp t
  apply h.search m (hw.onMap m) ((sv.left h.sample).onMap m) _ ci (q.onMap t) (b.onMap t)
  intro W l j c
  exact sy (m.comp l) _ (c.inl _)

end Layout

def offset {j t : ℕ} (h : j ≤ t) (i : Fin j) : Fin t :=
  ⟨t-j+i.val,by have := i.isLt; omega⟩
theorem offset_step {j t : ℕ} (h : j < t) (i : Fin j) :
    offset h i.succ = offset h.le i := by apply Fin.ext; simp [offset]; omega
@[simp] theorem offset_self {t : ℕ} (i : Fin t) : offset le_rfl i = i := by simp [offset]

theorem Idx.offset {j : X → ℕ} {i : ∀ x, Fin (j x)} (h : ∀ x, j x ≤ T x)
    (t : Count X T) (c : Count X j) (a : Idx X i) :
    Idx X (fun x => Uniform.offset (h x) (i x)) := (t.big.sub c.big).add a.val

namespace Layout
variable {s : ∀ x, Roll (S x) (n x) (N x) (T x)}
  {d : ∀ x, Slot (P x) (N x) (T x) → Code}

set_option maxHeartbeats 1000000 in
theorem loop (h : Layout X a p N) (hw : Count X w) (ht : Count X T)
    (hg : Build X w g) (hz : Series X w z) (cs : Idx X s) (hd : Series X w d) :
    Build X w (fun x => Emit.loop (a x) (p x) (g x) (z x) (s x) (d x) (fun _ => .num 0)) := by
  let f (x : X) (j : ℕ) (e : j ≤ T x) :=
    Emit.loop (a x) (p x) (g x) (z x) (s x ∘ offset e)
      (fun i => d x (offset e i.1,i.2))
      (fun i => if j = T x then .num 0 else load .state i)
  apply (Fast.up ht (fun x j e => binaryCode (w x) (f x j e)) ?_ ?_).eq
    fun x => by simp [f,Function.comp_def]
  · have m := (h.slot (Count.const 0)).succ
    have z : Build X w (fun x => load .state
        (none : Option (Slot (P x) (N x) 0))) := .load _ (.none _) m
    simp only [f,Emit.loop]
    exact Build.ite ((Num.const 0).equal ht.big) (Build.lit 0) z
  intro Y r i ci prev
  let j (y : Y) := (i y).val
  have u := h.onMap r
  have t := ht.onMap r
  have c : Idx Y (fun y => s (r y) ∘ offset (i y).isLt) := by
    apply Idx.make ci.succ u.stage
    intro Z q l cl
    have a := Idx.offset (fun z => (i (q z)).isLt) (t.onMap q) (ci.succ.onMap q) (Idx.fin cl.big)
    exact (cs.onMap (r.comp q)).get (u.stage.onMap q) (a.index (t.onMap q))
  have a : Series Y (fun y => w (r y)) (fun y (l : Slot (P (r y)) (N (r y)) (j y+1)) =>
      d (r y) (offset (i y).isLt l.1,l.2)) := by
    intro Z q l cl
    have b := u.pos.big.onMap q
    exact hd (r.comp q) _ ((Idx.offset (fun z => (i (q z)).isLt)
      (t.onMap q) (ci.succ.onMap q) (cl.left b)).pair (cl.right b) b)
  have b : Series Y (fun y => w (r y)) (fun y
      (l : Option (Slot (P (r y)) (N (r y)) (j y+1))) =>
      if j y+1 = T (r y) then Code.num 0 else load .state l) := by
    intro Z q l cl
    exact Build.ite ((ci.succ.big.equal t.big).onMap q) (.lit 0)
      (.load _ cl ((u.slot ci.succ).succ.onMap q))
  apply u.wrap (hw.onMap r) ci (hg.onMap r) (hz.onMap r) c a b
  apply prev.eq
  intro y
  have e := (i y).isLt.ne
  have z' : Fin.tail (s (r y) ∘ offset (i y).isLt) =
      s (r y) ∘ offset (i y).isLt.le := by
    funext l; exact congrArg (s (r y)) (offset_step _ l)
  simp only [f,z',if_neg e]
  simp only [Function.comp_def,rest,offset_step]
end Layout
end DNF.Uniform
