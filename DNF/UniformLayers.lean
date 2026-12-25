import DNF.UniformLine

/-! Rewrite the recursive Cartesian computation as a bottom-up array
update. One full grid of pointers suffices at each depth. The same
line program is invoked at every node, including at depth zero. -/
namespace DNF.Uniform
open Restriction Run Emit Color Cartesian
namespace Layers
variable {n b κ : ℕ} (p : Procedure n κ) (l : Emit.Line n p.coins)

def paste : ∀ s : List (Fin b), (Fin b → Fin κ) → Index κ s → Fin b → Fin κ
  | [],a,_ => a
  | i::s,a,u => paste s (Function.update a i (u (0 : Fin (s.length+1)))) (Fin.tail u)

theorem pasted (s : List (Fin b)) (h : s.Nodup) (a : Fin b → Fin κ) (u : Index κ s) :
    (∀ j, j ∉ s → paste s a u j = a j) ∧ ∀ j, paste s a u (s.get j) = u j := by
  induction s generalizing a with
  | nil => exact ⟨fun _ _ => rfl,fun j => Fin.elim0 j⟩
  | cons i s ih =>
    obtain ⟨e,d⟩ := List.nodup_cons.mp h
    rw [paste]
    obtain ⟨v,w⟩ := ih d (Function.update a i (u (0 : Fin (s.length+1)))) (Fin.tail u)
    constructor
    · intro j g
      simp only [List.mem_cons,not_or] at g
      rw [v _ g.2,Function.update_of_ne g.1]
    intro j; cases j using Fin.cases with
    | zero => exact (v i e).trans (Function.update_self ..)
    | succ j => exact w j

theorem addressed (s : List (Fin b)) (h : s.Nodup) (t : Procedure.Seeds p.coins s)
    (u : Index κ s) (a : Rows n b) :
    (∀ j, j ∉ s → p.address s t u a j = a j) ∧
    ∀ j, p.address s t u a (s.get j) = p.site (t j) (u j) := by
  induction s generalizing a with
  | nil => exact ⟨fun _ _ => rfl,fun j => Fin.elim0 j⟩
  | cons i s ih =>
    obtain ⟨e,d⟩ := List.nodup_cons.mp h
    rw [Procedure.address]
    obtain ⟨v,w⟩ := ih d (Fin.tail t) (Fin.tail u)
      (Procedure.insert i (p.site (t (0 : Fin (s.length+1))) (u (0 : Fin (s.length+1)))) a)
    constructor
    · intro j g
      simp only [List.mem_cons,not_or] at g
      rw [v _ g.2]
      simp [Procedure.insert,Equiv.funSplitAt_symm_apply,g.1]
    intro j; cases j using Fin.cases with
    | zero =>
      refine (v i e).trans ?_
      simp [Procedure.insert,Equiv.funSplitAt_symm_apply]
    | succ j => exact w j

def idx (i : Fin b) := Fin.cast (List.length_finRange (n := b)).symm i
@[simp] theorem get_idx (i : Fin b) : (List.finRange b).get (idx i) = i := by
  simp [idx,List.get_eq_getElem]
@[simp] theorem idx_get (i : Fin (List.finRange b).length) :
    idx ((List.finRange b).get i) = i := by simp [idx,List.get_eq_getElem]

theorem locate {m : ℕ} (t : Grid p b m) (i : Addresses b κ) (j : Fin n) :
    p.locate t i j = p.site (t.2.1 (idx (t.1 j))) (i (idx (t.1 j))) j := by
  have h := (addressed p _ (List.nodup_finRange b) t.2.1 i (fun _ _ => false)).2 (idx (t.1 j))
  rw [get_idx] at h
  exact congrFun h j

abbrev Layer (b κ : ℕ) := (Fin b → Fin κ) → Code

def advance (t : Fin b → Word p.coins) (z : Emit.Matrix n b)
    (j : Fin b) (v : Layer b κ) : Layer b κ :=
  fun i => .bind .data (row fun k => v (Function.update i j k)) (l (t j) (z j))

theorem layers (t : Fin b → Word p.coins) (d : Layer b κ) (z : Emit.Matrix n b)
    (s : List (Fin b)) (h : s.Nodup) (i : Fin b → Fin κ) (u : Emit.Matrix n b)
    (e : ∀ j ∈ s, u j = z j) :
    Emit.compute p l s (t ∘ s.get) (d ∘ paste s i) u = s.foldr (advance p l t z) d i := by
  induction s generalizing i u with
  | nil => rfl
  | cons j s ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [Emit.compute,List.foldr_cons,advance,e j (by simp)]
    apply congrArg (fun r => Code.bind .data r (l (t j) (z j)))
    apply congrArg (@row (Fin κ) _)
    funext k
    have eq : (fun r : Index κ s => (d ∘ paste (j::s) i) (Fin.cons k r)) =
        d ∘ paste s (Function.update i j k) := by
      funext r; simp only [Function.comp_apply,paste,Fin.cons_zero,Fin.tail_cons]
    rw [eq]
    apply ih b (Function.update i j k)
    intro x hx
    have ne : x ≠ j := by rintro rfl; contradiction
    simp [Emit.insert,ne,e x (by simp [hx])]

theorem compute [NeZero κ] (t : Procedure.Seeds p.coins (List.finRange b))
    (d : Addresses b κ → Code) (z : Emit.Matrix n b) :
    Emit.compute p l _ t d z =
      (List.ofFn (id : Fin b → Fin b)).foldr (advance p l (t ∘ idx) z)
        (fun a => d (a ∘ (List.finRange b).get)) (fun _ => 0) := by
  rw [List.ofFn_id,← layers p l _ _ _ _ (List.nodup_finRange b) _ z (fun _ _ => rfl)]
  congr 1
  · funext i; simp [idx]
  · funext a; simp only [Function.comp_apply]
    apply congrArg d; funext i
    exact ((pasted _ (List.nodup_finRange b) (fun _ => 0) a).2 i).symm
end Layers
end DNF.Uniform
