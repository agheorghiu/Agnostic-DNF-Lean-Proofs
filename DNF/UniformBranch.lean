import DNF.UniformBatch

/-! Closure under a public branch. Neither program must run within
the other program's budget on the unselected part of the domain. -/
namespace DNF.Uniform
open Restriction Run
variable {X : Domain} {n : X → ℕ} {p : X → Prop}

theorem Poly.cases (p : X → Prop)
    (l : Poly (restrict X p) (fun x => n x.val))
    (r : Poly (restrict X (fun x => ¬p x)) (fun x => n x.val)) : Poly X n := by
  obtain ⟨a,c⟩ := l; obtain ⟨b,d⟩ := r
  refine ⟨a+b,fun x => ?_⟩
  by_cases h : p x
  · exact (c ⟨x,h⟩).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  exact (d ⟨x,h⟩).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

def narrow {Y : Domain} (r : Map Y X) (h : ∀ y, p (r y)) : Map Y (restrict X p) :=
  ⟨fun y => ⟨r y,h y⟩,r.size,r.get⟩

theorem Count.cases (t : Test X p)
    (l : ∀ {Y} (r : Map Y X), (∀ y, p (r y)) → Count Y (fun y => n (r y)))
    (k : ∀ {Y} (r : Map Y X), (∀ y, ¬p (r y)) → Count Y (fun y => n (r y))) :
    Count X n :=
  ⟨t.cases (fun r h => (l r h).code) (fun r h => (k r h).code),
    Poly.cases p (l (Uniform.sub X p) (fun x => x.property)).bound
      (k (Uniform.sub X (fun x => ¬p x)) (fun x => x.property)).bound⟩

theorem Produces.cases {v : ∀ x, Word (n x) → Bool} (t : Test X p)
    (l : ∀ {Y} (r : Map Y X), (∀ y, p (r y)) → Produces Y (fun y => v (r y)))
    (k : ∀ {Y} (r : Map Y X), (∀ y, ¬p (r y)) → Produces Y (fun y => v (r y))) :
    Produces X v := by
  classical
  obtain ⟨a,c,d,e⟩ := l (sub X p) (fun x => x.property)
  obtain ⟨b,f,g,h⟩ := k (sub X (fun x => ¬p x)) (fun x => x.property)
  let u (x : X) := if j : p x then a ⟨x,j⟩ else b ⟨x,j⟩
  refine ⟨u,?_,?_,?_⟩
  · apply t.cases
    · intro Y r z; exact Fast.eq (c.onMap (narrow r z)) fun _ => by simp [u,z,narrow]
    intro Y r z
    exact Fast.eq (f.onMap (narrow (p := fun x => ¬p x) r z)) fun _ => by simp [u,z,narrow]
  · apply Poly.cases p
    · exact d.mono fun x => by simp [u,x.property]
    exact g.mono fun x => by simp [u,x.property]
  intro x i
  dsimp only [u]; split
  · rename_i j; exact e ⟨x,j⟩ i
  rename_i j; exact h ⟨x,j⟩ i

theorem Trains.cases {d : ∀ x, Run.Learner (n x)} (t : Test X p) (s : Count X n)
    (l : ∀ {Y} (r : Map Y X), (∀ y, p (r y)) → Trains Y (fun y => d (r y)))
    (k : ∀ {Y} (r : Map Y X), (∀ y, ¬p (r y)) → Trains Y (fun y => d (r y))) :
    Trains X d := by
  refine ⟨s,Count.cases t (fun r h => (l r h).coins) (fun r h => (k r h).coins),
    Count.cases t (fun r h => (l r h).queries) (fun r h => (k r h).queries),?_,?_⟩
  · intro Y r z i c a
    apply Idx.ofCode (s.word.onMap r)
    apply (t.onMap r).cases
    · intro Z q e
      exact ((l (r.comp q) e).sites (Map.id Z) _ _ (c.onMap q) (a.onMap q)).codeFast
    intro Z q e
    exact ((k (r.comp q) e).sites (Map.id Z) _ _ (c.onMap q) (a.onMap q)).codeFast
  intro Y r z i c a
  apply Produces.cases (t.onMap r)
  · intro Z q e; exact (l (r.comp q) e).fit (Map.id Z) (c.onMap q) (a.onMap q)
  intro Z q e; exact (k (r.comp q) e).fit (Map.id Z) (c.onMap q) (a.onMap q)
end DNF.Uniform
