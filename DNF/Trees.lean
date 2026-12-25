import DNF.Disjoint

/-! Partial decision trees. The leaf predicate is evaluated under the
initial restriction together with all the answers on the path. -/
noncomputable section
open Finset
namespace DNF.Switch
open Restriction
variable {n d a j m t : ℕ} {r : Mask n} {P Q : Mask n → Prop}

def blank : Mask n := fun _ => none
def put (r : Mask n) (i : Fin n) (b : Bool) : Mask n := Function.update r i (some b)
def overlay (h r : Mask n) : Mask n := fun i => (h i).or (r i)
def Ext (r q : Mask n) := ∀ i b, r i = some b → q i = some b

@[simp] theorem overlay_blank (r : Mask n) : overlay blank r = r := rfl
@[simp] theorem put_self (r : Mask n) (i : Fin n) (b : Bool) : put r i b i = some b :=
  Function.update_self _ _ _
theorem put_other (r : Mask n) {i k : Fin n} (b : Bool) (h : k ≠ i) :
    put r i b k = r k := Function.update_of_ne h _ _

theorem overlay_put (h r : Mask n) (i : Fin n) (x y : Bool) :
    overlay (put h i x) (put r i y) = put (overlay h r) i x := by
  funext k
  by_cases e : k = i
  · simp [e,overlay]
  · simp [overlay,put_other _ _ e]

theorem Ext.overlay_left (h : Mask n) {q : Mask n} (e : Ext r q) :
    Ext (overlay h r) (overlay h q) := by
  intro i b hi
  cases k : h i with
  | none => simpa [overlay,k] using e i b (by simpa [overlay,k] using hi)
  | some v => simpa [overlay,k] using hi

inductive Tree (P : Mask n → Prop) : Mask n → ℕ → Prop
  | leaf {r d} : P r → Tree P r d
  | query {r d} (i : Fin n) : r i = none →
      (∀ b, Tree P (put r i b) d) → Tree P r (d+1)

namespace Tree
theorem weaken (h : Tree P r d) (h' : d ≤ j) : Tree P r j := by
  induction h generalizing j with
  | leaf hp => exact .leaf hp
  | query i e _ ih =>
    cases j with
    | zero => omega
    | succ j => exact .query i e fun b => ih b (by omega)

theorem bind (h : Tree P r d) (k : ∀ v, P v → Tree Q v a) : Tree Q r (a+d) := by
  induction h with
  | leaf hp => exact (k _ hp).weaken (by omega)
  | query i e _ ih => exact .query i e ih

theorem map (h : Tree P r d) (k : ∀ v, P v → Q v) : Tree Q r d := by
  simpa using h.bind (a := 0) (Q := Q) (fun v hv => .leaf (k v hv))

theorem full (h : ∀ v, (∀ i, v i ≠ none) → P v) : Tree P r n := by
  let free := fun v : Mask n => univ.filter (fun i => v i = none)
  suffices ∀ k : ℕ, ∀ v, (free v).card ≤ k → Tree P v k from
    this n r (by simpa using (free r).card_le_univ)
  intro k
  induction k with
  | zero =>
    intro v hv
    exact .leaf (h v fun i hi => by
      have := card_pos.mpr (show (free v).Nonempty from ⟨i,by simp [free,hi]⟩)
      omega)
  | succ k ih =>
    intro v hv
    by_cases he : ∃ i, v i = none
    · obtain ⟨i,hi⟩ := he
      refine .query i hi fun b => ih _ ?_
      have eq : free (put v i b) = (free v).erase i := by
        ext l
        by_cases e : l = i <;> simp [free,e,put,Function.update_of_ne]
      rw [eq,card_erase_of_mem (by simp [free,hi])]
      omega
    · exact .leaf (h v (not_exists.mp he))

theorem bad_answer (h : ¬Tree P r (d+1)) (i : Fin n) (hi : r i = none) :
    ∃ b, ¬Tree P (put r i b) d := by
  by_contra! k
  exact h (.query i hi k)
end Tree

def Fixed (f : Word n → ℝ) (r : Mask n) :=
  ∀ x y, f (complete r x) = f (complete r y)

theorem fixed_total (f : Word n → ℝ) (h : ∀ i, r i ≠ none) : Fixed f r := by
  intro x y
  apply congrArg
  funext i
  cases e : r i with
  | none => exact (h i e).elim
  | some b => simp [complete,e]

abbrev Formula (n : ℕ) := List (Pattern n)
abbrev Family (n m : ℕ) := Fin m → Formula n
def Width (C : Family n m) (t : ℕ) := ∀ i, ∀ T ∈ C i, T.vars.card ≤ t
def Ready (C : Family n m) (a : ℕ) (r : Mask n) :=
  ∀ i, Tree (Fixed (cnf (C i))) r a

theorem all_ready (C : Family n m) (a : ℕ) (r : Mask n) :
    Tree (Ready C a) r n :=
  Tree.full fun _ h _ => Tree.leaf (fixed_total _ h)

def depth (C : Family n m) (a : ℕ) (r : Mask n) := by
  classical
  exact Nat.find (show ∃ j, Tree (Ready C a) r j from ⟨n,all_ready C a r⟩)

theorem depth_spec (C : Family n m) (a : ℕ) (r : Mask n) :
    Tree (Ready C a) r (depth C a r) := by
  classical
  exact Nat.find_spec (show ∃ j, Tree (Ready C a) r j from ⟨n,all_ready C a r⟩)

theorem depth_le {C : Family n m} (h : Tree (Ready C a) r j) : depth C a r ≤ j := by
  classical
  exact Nat.find_min' (show ∃ j, Tree (Ready C a) r j from ⟨n,all_ready C a r⟩) h

open Classical in
def first : Formula n → Mask n → Option (Pattern n)
  | [], _ => none
  | T::F, v => if T.possible v then some T else first F v

theorem possible_of_ext {q : Mask n} {T : Pattern n} (e : Ext r q) (h : T.possible q) :
    T.possible r := by
  intro i hi
  cases k : r i with
  | none => exact .inl rfl
  | some b => simpa [e i b k] using h i hi

theorem first_info {F : Formula n} {T : Pattern n} (h : first F r = some T) :
    T ∈ F ∧ T.possible r ∧ ∀ q, Ext r q → T.possible q → first F q = some T := by
  induction F with
  | nil => simp [first] at h
  | cons U F ih =>
    rw [first] at h
    split at h
    · rename_i k
      cases h
      exact ⟨List.mem_cons_self,k,fun q _ hq => by rw [first,if_pos hq]⟩
    · rename_i k
      obtain ⟨hm,hp,he⟩ := ih h
      refine ⟨List.mem_cons_of_mem _ hm,hp,fun q e hq => ?_⟩
      rw [first,if_neg (fun hp => k (possible_of_ext e hp)),he q e hq]

theorem first_hard {F : Formula n} (hard : ¬Tree (Fixed (cnf F)) r d) :
    ∃ T, first F r = some T ∧ (T.rest r).vars.Nonempty := by
  have nf : ¬Fixed (cnf F) r := fun hf => hard (.leaf hf)
  clear hard
  induction F with
  | nil => exact (nf (by intro x y; rfl)).elim
  | cons T F ih =>
    rw [show first (T::F) r = _ from first.eq_2 _ _ _]
    split
    · rename_i hp
      refine ⟨T,rfl,?_⟩
      by_contra h
      have hh (x) : T.holds (complete r x) :=
        (T.holds_iff _ _).mpr ⟨hp, fun i hi => (h ⟨i,hi⟩).elim⟩
      exact nf (by intro x y; simp [cnf,Pattern.clause,hh])
    · rename_i hp
      apply ih
      exact fun k => nf (by intro x y; simp [cnf,Pattern.clause,Pattern.holds_iff,hp,k x y])

end DNF.Switch
