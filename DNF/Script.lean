import DNF.Enumeration

/-! Here `a` measures literal occurrences. The coarser charge `a*D`
used in the pruning proof is an upper bound on this length. -/
noncomputable section
open Finset
namespace DNF.Naming
open Description Restriction
variable {n D k a : ℕ} {F : Region n} {J : Names n} {O : Order n D}

inductive Script (O : Order n D) : ℕ → Region n → Names n → Prop
  | start : Script O 0 (fun _ => True) ∅
  | forbid {a F J} (h : Script O a F J) (T : Pattern n)
      (lo : 0 < T.vars.card) (hi : T.vars.card ≤ D) :
      Script O (a+T.vars.card) (exclude F T) (J ∪ T.vars)
  | hit {a F J} (h : Script O a F J) (i : Fin (O F J).m) :
      Script O (a+((O F J).item i).vars.card) ((O F J).child i) J

def Short (O : Order n D) (k : ℕ) (Q : Region n) :=
  ∃ a F J, Script O a F J ∧ a ≤ k ∧ Q = (O F J).stop

theorem script (b : Built O a F J) : ∃ t ≤ a*D, Script O t F J := by
  induction b with
  | start => exact ⟨0,by simp,.start⟩
  | forbid _ T lo hi ih =>
    obtain ⟨_,e,h⟩ := ih
    exact ⟨_,by rw [Nat.succ_mul]; exact Nat.add_le_add e hi,h.forbid T lo hi⟩
  | hit _ i ih =>
    obtain ⟨_,e,h⟩ := ih
    exact ⟨_,by rw [Nat.succ_mul]; exact Nat.add_le_add e (Menu.valid _ i).2.2.1,h.hit i⟩

theorem shorter {Q : Region n} (h : Test O k Q) : Short O k Q := by
  obtain ⟨a,F,J,b,hk,rfl⟩ := h
  obtain ⟨t,e,v⟩ := script b
  exact ⟨t,F,J,v,e.trans hk,rfl⟩

theorem Script.scope (b : Script O a F J) : onVars F J ∧ J.card ≤ a := by
  induction b with
  | start => simp [onVars]
  | @forbid a F J _ T _ _ ih =>
    refine ⟨?_,(card_union_le _ _).trans (Nat.add_le_add_right ih.2 _)⟩
    rintro x y e ⟨hx,hn⟩
    exact ⟨ih.1 x y (fun i h => e i (mem_union_left _ h)) hx,
      fun hy => hn (fun i h => (e i (mem_union_right _ h)).trans (hy i h))⟩
  | hit _ i ih => exact ⟨Menu.child_local _ ih.1 i,ih.2.trans (Nat.le_add_right _ _)⟩

theorem reorder {p : Perm n} (h : Script (byName O) a F J) (hp : StrictMonoOn p ↑J) :
    Script (byName O) a (push p F) (J.image p) := by
  induction h with
  | start => simpa [push] using (Script.start (O := byName O))
  | @forbid a F J _ T lo hi ih =>
    have k := (ih (hp.mono (show (↑J : Set (Fin n)) ⊆ ↑(J ∪ T.vars) from
      fun _ hx => mem_union_left _ hx))).forbid (move p T)
      (by simpa [move,card_image_of_injective _ p.injective] using lo)
      (by simpa [move,card_image_of_injective _ p.injective] using hi)
    have e : push p (exclude F T) = exclude (push p F) (move p T) := by
      funext x; simp [push,exclude,move_holds]
    rw [e,image_union]
    simpa only [move,card_image_of_injective _ p.injective] using k
  | hit h i ih =>
    obtain ⟨j,hj,c⟩ := (menus O h.scope.1 hp).1 i
    rw [← hj,← c]; exact (ih hp).hit j

end DNF.Naming
