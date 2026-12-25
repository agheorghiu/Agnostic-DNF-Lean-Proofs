import DNF.UniformGrid

/-! Defunctionalize the continuation in `Emit.history`. A pass over
the selected prefix wraps the current program in one binding per grid. -/
namespace DNF.Uniform
open Restriction Run Color Emit
namespace Chain
variable {n i κ b m : ℕ} [NeZero b] (p : Procedure n κ) (l : Emit.Line n p.coins)
  (t : Fin i → Grid p b m) (d : Fin i × Addresses b κ → Code) (k : Predict n → Code)

def value (j : ℕ) : Predict n :=
  if h : j < i then Emit.grid p l (t ⟨j,h⟩) (load .history) else fun _ => .num 0

def pending : ℕ → Predict n → Code
  | 0 => k
  | j+1 => fun prev =>
    if h : j < i then
      let a : Fin i := ⟨j,h⟩
      let r := i-(j+1)
      let next := fun x => Code.gate .div
        (.gate .add (.gate .mul (.num r) (prev (flag ∘ p.locate (t a) x))) (d (a,x))) (.num (r+1))
      .bind .history (row next) (pending j (value p l t j))
    else .num 0

def stage (j : ℕ) := pending p l t d k j (value p l t j)

theorem correct : Emit.history p l t d k = stage p l t d k i := by
  induction i generalizing k with
  | zero => simp [stage,pending,value,Emit.history]
  | succ i ih =>
    rw [Emit.history,ih]
    let k' := fun prev : Predict n =>
      let next := fun x => Code.gate .div
        (.gate .add (.gate .mul (.num i) (prev (flag ∘ p.locate (t 0) x))) (d (0,x))) (.num (i+1))
      Code.bind .history (row next) (k (Emit.grid p l (t 0) (load .history)))
    have e (j) : value p l (Fin.tail t) j = value p l t (j+1) := by
      by_cases h : j < i
      · simp only [value,dif_pos h,dif_pos (Nat.succ_lt_succ h)]; rfl
      simp [value,h]
    have a (j) (hj : j ≤ i) :
        pending p l (Fin.tail t) (fun x => d (x.1.succ,x.2)) k' j = pending p l t d k (j+1) := by
      induction j with
      | zero => simp [pending,value,k']
      | succ j g =>
        have h : j < i := hj
        simp only [pending,dif_pos h,dif_pos (Nat.succ_lt_succ h),g h.le,e,Nat.succ_sub_succ_eq_sub]
        rfl
    unfold stage
    exact congr (a i le_rfl) (e i)

theorem step (j : Fin i) :
    stage p l t d k (j.val+1) =
      let r := i-(j.val+1)
      Code.bind .history (row fun x => Code.gate .div
        (.gate .add (.gate .mul (.num r) (value p l t (j.val+1) (flag ∘ p.locate (t j) x)))
          (d (j,x))) (.num (r+1))) (stage p l t d k j.val) := by
  simp only [stage,pending,dif_pos j.isLt]
end Chain

variable {X : Domain} {n w b m i L B : X → ℕ} {v : ∀ x, Lines (n x)}
  {f : ∀ x, Emit.Line (n x) (v x).run.coins}
  [∀ x, NeZero (b x)]
  {t : ∀ x, Fin (i x) → Grid (v x).run (b x) (m x)}
  {d : ∀ x, Fin (i x) × Addresses (b x) (v x).width → Code}

namespace GridData
theorem value (h : GridData X v f b m) (hw : Count X w) (hi : Count X i)
    (c : Idx X t) {j : X → ℕ} (a : Count X j)
    {z : ∀ x, Fin (n x) → Code} (g : Series X w z) :
    Build X w (fun x => Chain.value (v x).run (f x) (t x) (j x) (z x)) := by
  unfold Build
  apply (a.big.lt hi.big).cases
  · intro Y r e
    simp only [Chain.value,dif_pos (e _)]
    have s := h.onMap r
    exact s.grid (hw.onMap r) ((c.onMap r).get (j := fun y => ⟨_,e y⟩) s.seed (a.onMap r))
      (Series.load _ s.positions) (g.onMap r)
  intro Y r e; simp only [Chain.value,dif_neg (e _)]; exact Build.lit 0

theorem history (h : GridData X v f b m) (hw : Count X w) (hi : Count X i)
    (c : Idx X t) (g : Series X w d) {k : ∀ x, Predict (n x) → Code}
    (init : Build X w (fun x => k x (Chain.value (v x).run (f x) (t x) 0))) :
    Build X w (fun x => Emit.history (v x).run (f x) (t x) (d x) (k x)) := by
  simp only [Chain.correct]
  apply Fast.up hi (fun x j _ => binaryCode (w x)
    (Chain.stage (v x).run (f x) (t x) (d x) (k x) j)) init
  intro Y r j cj prev
  simp only [Chain.step]
  have s := h.onMap r
  have y := (c.onMap r).get s.seed cj
  have rem := (hi.onMap r).sub cj.succ.big
  apply Build.bind .history s.positions _ prev
  intro Z q u cu
  let a := r.comp q
  have o := h.onMap a
  have z := h.locate a _ _ (y.onMap q) cu
  have e := hw.onMap a
  have p := o.value e (hi.onMap a) (c.onMap a) (cj.succ.onMap q) (Series.flag z o.dim)
  have d' := g a _ ((Idx.fin (cj.big.onMap q)).pair cu o.positions.big)
  have m := rem.onMap q
  exact (((Build.num m.big).gate e .mul p).gate e .add d').gate e .div (.num m.succ.big)

omit [∀ x, NeZero (b x)] in
theorem sequence (h : GridData X v f b m) (l : Count X L) (a : Num X B) :
    Rad X (fun x => Sequence (v x).run (b x) (m x) (L x) (B x)) :=
  (l.pow 2).big.mul ((h.seed.pow (l.pow 2)).mul
    ((Num.const 2).mul (l.big.mul (a.mul h.pads.big))))
omit [∀ x, NeZero (b x)] in
theorem points (h : GridData X v f b m) (l : Count X L) (a : Num X B) :
    Sites X (fun x => Run.pointsAt (v x).run (b := b x) (m := m x) (L := L x) (B := B x)) := by
  intro Y r s j c e
  have u := (Num.const 2).mul (l.big.mul (a.mul h.pads.big))
  have b := h.positions.big.onMap r
  have t := (c.right (((h.seed.pow (l.pow 2)).mul u).onMap r)).left (u.onMap r)
  exact h.locate r _ _ (t.get (h.seed.onMap r) ((e.left b).index ((l.pow 2).onMap r))) (e.right b)

set_option maxHeartbeats 1000000 in
theorem rounded (h : GridData X v f b m) (hw : Count X w) (l : Count X L) (a : Num X B)
    {s : ∀ x, Sequence (v x).run (b x) (m x) (L x) (B x)}
    {e : ∀ x, Fin (L x^2) × Addresses (b x) (v x).width → Code}
    (c : Idx X s) (g : Series X w e) :
    Build X w (fun x => Emit.rounded (v x).run (f x) (s x) (e x)) := by
  have u := (Num.const 2).mul (l.big.mul (a.mul h.pads.big))
  have r := (h.seed.pow (l.pow 2)).mul u
  have j := (c.left r).index (l.pow 2)
  have y := (c.right r).left u
  have cut := (Build.num ((c.right r).right u).val.succ).gate hw .div (.num u)
  let v' := fun x (i : Fin (s x).1.val) => (s x).2.1 (i.castLE (s x).1.isLt.le)
  have cv : Idx X v' := by
    apply Idx.make j h.seed
    intro Y q i ci
    exact (y.onMap q).get (j := fun x => (i x).castLE (s (q x)).1.isLt.le) (h.seed.onMap q) ci
  unfold Emit.rounded
  refine h.history hw j cv ?_ ?_
  · intro Y q i ci
    have v := h.positions.big.onMap q
    exact g q _ ((Idx.fin (ci.left v).val).pair (ci.right v) v)
  have val := h.value hw j cv (Count.const 0) (Series.load .input h.dim)
  have score := (((Build.num j.big).gate hw .mul val).gate hw .div (.num l.big)).unary hw .clip
  exact (Build.lit 0).gate hw .le ((((Build.lit 1).gate hw .add score).gate hw .div
    (.lit 2)).gate hw .sub cut)
end GridData
end DNF.Uniform
