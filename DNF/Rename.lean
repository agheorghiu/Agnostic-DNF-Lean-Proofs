import DNF.Library

/-! A common ordering of rare patterns. Renumbering any set of named bits
in increasing order preserves every instruction, including the entire
ordered first-hit list of a conditional-probability instruction. -/
noncomputable section
open Finset
namespace DNF.Naming
open Description Restriction
variable {n D k a : ℕ} {F : Region n} {J : Names n}

def first (n k : ℕ) := univ.filter (fun i : Fin n => i.val < k)

theorem first_mem {i : Fin n} : i ∈ first n k ↔ i.val < k := by simp [first]

def initial {k n : ℕ} (h : k ≤ n) : Fin k ≃o (first n k) where
  toFun i := ⟨i.castLE h, first_mem.mpr i.isLt⟩
  invFun i := ⟨i.val.val,first_mem.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def sortMap (J : Names n) : J ≃o (first n J.card) :=
  (J.orderIsoOfFin rfl).symm.trans (initial (by simpa using card_le_univ J))

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def sort (J : Names n) : Perm n := (sortMap J).toEquiv.extendSubtype

theorem sort_mem (hi : i ∈ J) : sort J i ∈ first n J.card := by
  rw [sort,Equiv.extendSubtype_apply_of_mem _ _ hi]
  exact (sortMap J ⟨i,hi⟩).property

theorem mono (J : Names n) : StrictMonoOn (sort J) ↑J := by
  intro i hi j hj h
  rw [sort,Equiv.extendSubtype_apply_of_mem _ _ hi,Equiv.extendSubtype_apply_of_mem _ _ hj]
  exact (sortMap J).strictMono (show (⟨i,hi⟩ : J) < ⟨j,hj⟩ from h)

theorem sorted (J : Names n) : J.image (sort J) = first n J.card := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hi => sort_mem hi) ?_
  intro i hi
  obtain ⟨j,hj⟩ := (sortMap J).surjective ⟨i,hi⟩
  exact mem_image.mpr ⟨j.val,j.property,by
    rw [sort,Equiv.extendSubtype_apply_of_mem _ _ j.property]
    exact congrArg Subtype.val hj⟩

theorem agree {p : Perm n} (hp : StrictMonoOn p ↑J) (i : Fin n) (hi : i ∈ J) :
    sort (J.image p) (p i) = sort J i := by
  let f := J.orderEmbOfFin rfl
  let A := first n J.card
  have ha : A.card = J.card := by rw [show A = _ from (sorted J).symm,
    card_image_of_injective _ (sort J).injective]
  have mem (i) : f i ∈ J := J.orderEmbOfFin_mem _ i
  have m (i) : p (f i) ∈ J.image p := mem_image_of_mem p (mem i)
  have e1 : (fun j => sort J (f j)) = A.orderEmbOfFin ha :=
    orderEmbOfFin_unique ha (fun j => sort_mem (mem j))
      (fun _ _ h => mono _ (mem _) (mem _) (f.strictMono h))
  have e2 : (fun j => sort (J.image p) (p (f j))) = A.orderEmbOfFin ha := by
    apply orderEmbOfFin_unique ha
    · intro j; simpa [A,card_image_of_injective _ p.injective] using sort_mem (m j)
    · exact fun _ _ h => mono _ (m _) (m _) (hp (mem _) (mem _) (f.strictMono h))
  obtain ⟨j,hj⟩ := (J.orderIsoOfFin rfl).surjective ⟨i,hi⟩
  have e : f j = i := congrArg Subtype.val hj
  rw [← e]
  exact congrFun (e2.trans e1.symm) _

def push (p : Perm n) (F : Region n) : Region n := fun x => F (x ∘ p)
def move (p : Perm n) (T : Pattern n) : Pattern n := ⟨T.vars.image p,T.val ∘ p.symm⟩

theorem move_holds (p : Perm n) (T : Pattern n) (x : Word n) :
    (move p T).holds x ↔ T.holds (x ∘ p) := by
  simp [Pattern.holds,move]

theorem push_prob (p : Perm n) (F : Region n) : prob (push p F) = prob F := by
  exact uniform_equiv (p.symm.arrowCongr (Equiv.refl Bool)) (fun x => event (F x))

theorem move_rare (p : Perm n) {T : Pattern n} (h : rare D F J T) :
    rare D (push p F) (J.image p) (move p T) := by
  have e : meet (push p F) (move p T) = push p (meet F T) := by
    funext x; simp [meet,push,move_holds]
  unfold rare
  rw [e,push_prob,push_prob]
  simpa only [move,card_image_of_injective _ p.injective] using
    And.intro (image_subset_image (f := p) h.1) h.2

theorem pull_rare (p : Perm n) {T : Pattern n}
    (h : rare D (push p F) (J.image p) T) : rare D F J (move p.symm T) := by
  have eq : push p.symm (push p F) = F := by funext; simp [push,Function.comp_def]
  simpa [eq,image_image] using move_rare p.symm h

def pull (p : Perm n) (M : Menu D (push p F) (J.image p)) : Menu D F J where
  m := M.m
  item i := move p.symm (M.item i)
  valid i := pull_rare p (M.valid i)
  covers T h := by
    obtain ⟨i,hi⟩ := M.covers _ (move_rare p h)
    exact ⟨i,fun x => by simp [move_holds,hi,Function.comp_def]⟩

def byName (O : Order n D) : Order n D := fun _ J => pull (sort J) (O _ _)

variable {p : Perm n}

theorem same (h : onVars F J) (hp : StrictMonoOn p ↑J) :
    push (sort (J.image p)) (push p F) = push (sort J) F ∧
    (J.image p).image (sort (J.image p)) = J.image (sort J) := by
  constructor
  · funext x
    apply propext
    exact ⟨h _ _ (fun i hi => congrArg x (agree hp i hi)),
      h _ _ (fun i hi => congrArg x (agree hp i hi).symm)⟩
  · rw [sorted,sorted,card_image_of_injective _ p.injective]

theorem menus (O : Order n D) (h : onVars F J) (hp : StrictMonoOn p ↑J) :
    let U := byName O F J
    let V := byName O (push p F) (J.image p)
    (∀ i : Fin U.m, ∃ j : Fin V.m, V.child j = push p (U.child i) ∧
      (V.item j).vars.card = (U.item i).vars.card) ∧
    V.stop = push p U.stop := by
  let s := sort J
  let v := sort (J.image p)
  have eq (x : Word n) (i : Fin n) (hi : i ∈ J.image s) :
      (x ∘ v.symm) i = ((x ∘ p) ∘ s.symm) i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    change x (v.symm (s j)) = x (p (s.symm (s j)))
    rw [Equiv.symm_apply_apply,← show v (p j) = s j from agree hp j hj,
      Equiv.symm_apply_apply]
  have general {H K : Region n} {S T : Names n} (M : Menu D H S) (N : Menu D K T)
      (e : H = K) (u : S = T) (m : HEq M N) (d : S = J.image s) :
      (∀ i : Fin M.m, ∃ j : Fin N.m, ∀ x,
        (Pattern.first N.item j (x ∘ v.symm) ↔ Pattern.first M.item i ((x ∘ p) ∘ s.symm)) ∧
        (N.item j).vars.card = (M.item i).vars.card) ∧
      (∀ x, (∀ j, ¬(N.item j).holds (x ∘ v.symm)) ↔
        ∀ i, ¬(M.item i).holds ((x ∘ p) ∘ s.symm)) := by
    subst K T; cases m; subst S
    refine ⟨fun i => ⟨i,fun x => ?_⟩,fun x => ?_⟩ <;>
      simp only [Pattern.first,fun i => M.agree _ _ (eq x) i,and_self]
  obtain ⟨e,u⟩ := same h hp
  have he (H K : Region n) (S T : Names n) (a : H = K) (b : S = T) :
      HEq (O H S) (O K T) := by subst K T; rfl
  obtain ⟨c,z⟩ := general (O _ _) (O _ _) e.symm u.symm (he _ _ _ _ e.symm u.symm) rfl
  constructor
  · intro i
    obtain ⟨j,hj⟩ := c i
    refine ⟨j,?_,?_⟩
    · funext x
      exact propext (and_congr_right fun _ => by
        simpa only [byName,pull,Pattern.first,move_holds,s,v] using (hj x).1)
    · simpa only [byName,pull,move,card_image_of_injective _ (sort _).symm.injective,s,v]
        using (hj (fun _ => false)).2
  · funext x
    exact propext (and_congr_right fun _ => by
      simpa only [byName,pull,move_holds,s,v] using z x)

theorem rename {O : Order n D} (h : Built (byName O) a F J)
    (hp : StrictMonoOn p ↑J) :
    Built (byName O) a (push p F) (J.image p) := by
  induction h with
  | start => simpa [push] using (Built.start (O := byName O))
  | @forbid a F J h T lo hi ih =>
    have k := (ih (hp.mono (show (↑J : Set (Fin n)) ⊆ ↑(J ∪ T.vars) from
      fun _ hx => mem_union_left _ hx))).forbid (move p T)
      (by simpa [move,card_image_of_injective _ p.injective] using lo)
      (by simpa [move,card_image_of_injective _ p.injective] using hi)
    have e : push p (exclude F T) = exclude (push p F) (move p T) := by
      funext x; simp [push,exclude,move_holds]
    rw [e,image_union]; exact k
  | hit h i ih =>
    obtain ⟨j,hj,_⟩ := (menus O h.scope.1 hp).1 i
    rw [← hj]; exact (ih hp).hit j

end DNF.Naming
