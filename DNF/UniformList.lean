import DNF.UniformFold

/-! Lists of mixed-radix indices, stable filtering and finite predicates.
The filtered lists retain their order, which matters at a first hit. -/
namespace DNF.Uniform
open Data Numbered Restriction
variable {X Y : Domain} {I J : X → Type} [∀ x, Numbered (I x)] [∀ x, Numbered (J x)]
  {n : X → ℕ} {v : ∀ x, List (I x)}

theorem Idx.cons {i : ∀ x, I x} {a : ∀ x, Fin (n x) → I x}
    (h : Idx X i) (g : Idx X a) (d : Rad X I) :
    Idx X (fun x => Restriction.cons (i x) (a x)) := by
  apply (h.val.add (g.val.mul d)).eq
  intro x
  change rank (i x) + (∑ j, rank (a x j) * size (I x)^j.val) * size (I x) =
    ∑ j, rank (Restriction.cons (i x) (a x) j) * size (I x)^j.val
  rw [Fin.sum_univ_succ,Finset.sum_mul]
  simp [Restriction.cons,pow_succ,mul_assoc]

def indices {A : Type} [Numbered A] (l : List A) := cells (fun j => num (rank j)) l
def listing {A : Type} [Numbered A] (l : List A) := pair (num l.length) (indices l)
def Listed (X : Domain) {I : X → Type} [∀ x, Numbered (I x)] (v : ∀ x, List (I x)) :=
  Fast X (fun x => listing (v x)) ∧ Poly X (fun x => (v x).length)
namespace Listed
theorem onMap (h : Listed X v) (r : Map Y X) : Listed Y (fun y => v (r y)) :=
  ⟨h.1.onMap r,h.2.onMap r⟩
theorem len (h : Listed X v) : Count X (fun x => (v x).length) := ⟨h.1.fst,h.2⟩
theorem get {j : ∀ x, Fin (v x).length} (h : Listed X v) (d : Rad X I)
    (c : Count X (fun x => (j x).val)) : Idx X (fun x => (v x).get (j x)) :=
  .ofCode d (Fast.get (l := v) (f := fun _ i => num (rank i)) h.1.snd _ c fun _ => Fin.isLt _)
theorem cons {i : ∀ x, I x} (h : Listed X v) (a : Idx X i) :
    Listed X (fun x => i x :: v x) :=
  ⟨h.len.succ.code.pair (a.codeFast.pair h.1.snd),h.2.succ⟩
theorem member {i : ∀ x, I x} (h : Listed X v) (d : Rad X I) (a : Idx X i) :
    Test X (fun x => i x ∈ v x) := by
  apply (Test.any (p := fun x j => (v x).get j = i x) h.len
    (fun r _ c => ((h.onMap r).get (d.onMap r) c).equal (a.onMap r))).iff
  intro x; exact List.mem_iff_get.symm
theorem filter (h : Listed X v) (d : Rad X I) (p : ∀ x, I x → Bool)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      Test Y (fun y => p (r y) (i y) = true)) :
    Listed X (fun x => (v x).filter (p x)) := by
  let u (x : X) (j : ℕ) := ((v x).drop j).filter (p x)
  have b (x : X) (j) : (u x j).length ≤ (v x).length :=
    (List.length_filter_le _ _).trans (by simp)
  refine ⟨Fast.down h.len (fun x j _ => listing (u x j)) ?_ ?_,h.2.mono fun x => b x 0⟩
  · apply (Fast.const (pair (num 0) (num 0))).eq; intro x
    simp [u,listing,indices,cells]
  intro Y r j c prev
  have a := (h.onMap r).get (d.onMap r) c
  have e : Listed Y (fun y => u (r y) ((j y).val+1)) :=
    ⟨prev,(h.2.onMap r).mono fun _ => b ..⟩
  apply ((g r _ a).cond (e.cons a).1 prev).eq
  intro y; dsimp only [u]
  rw [List.drop_eq_getElem_cons (j y).isLt,List.filter_cons]
  simp only [List.get_eq_getElem]; split <;> rfl
end Listed

theorem Fast.mapAppend {t : ∀ x, List (J x)} {f : ∀ x, I x → J x} (d : Rad X I)
    (l : Count X (fun x => (v x).length)) (h : Fast X (fun x => indices (v x)))
    (g : Fast X (fun x => indices (t x)))
    (m : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      Idx Y (fun y => f (r y) (i y))) :
    Fast X (fun x => indices ((v x).map (f x) ++ t x)) := by
  have a : Listed X v := ⟨l.code.pair h,l.bound⟩
  apply Fast.down l (fun x j _ => indices (((v x).drop j).map (f x) ++ t x))
  · apply g.eq; intro x; simp
  intro Y r i hi prev
  apply ((m r _ ((a.onMap r).get (d.onMap r) hi)).codeFast.pair prev).eq
  intro y; dsimp only
  rw [List.drop_eq_getElem_cons (i y).isLt]; rfl

theorem Listed.patterns (s : Count X n) (l : Poly X (fun x => 3^n x)) :
    Listed X (fun x => Naming.patterns (n x)) := by
  have c : Count X (fun x => (Naming.patterns (n x)).length) := by
    simp only [Naming.pattern_count]; exact ((Num.const 3).pow s).count l
  refine ⟨c.code.pair (Fast.up s (fun _ j _ => indices (Naming.patterns j)) (.const _) ?_),c.bound⟩
  intro Y r i a prev
  have b : Count Y (fun y => (Naming.patterns (i y).val).length) := by
    simp only [Naming.pattern_count]
    exact ((Num.const 3).pow a).count ((l.onMap r).mono fun y =>
      Nat.pow_le_pow_right (by decide) (i y).isLt.le)
  have u (t : Option Bool) {z : ∀ y, List (Mask ((i y).val+1))}
      (hz : Fast Y (fun y => indices (z y))) :=
    Fast.mapAppend (f := fun _ => Restriction.cons t) ((Num.const 3).pow a) b prev hz
      (fun _ _ h => Idx.cons (Num.const _) h (Num.const 3))
  apply (u none (u (some false) (u (some true) (z := fun _ => []) Fast.zero))).eq
  intro y; simp [Naming.patterns,List.append_assoc]

noncomputable def db {A : Type} [Numbered A] (v : Finset A) :=
  array (size A) fun i => truth (code.symm i ∈ v)
def DB (X : Domain) {I : X → Type} [∀ x, Numbered (I x)] (v : ∀ x, Finset (I x)) :=
  Fast X (fun x => db (v x))

namespace DB
variable {a : ∀ x, Finset (I x)}
theorem onMap (h : DB X a) (r : Map Y X) : DB Y (fun y => a (r y)) := Fast.onMap h r
theorem make (s : Len X I)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      Test Y (fun y => i y ∈ a (r y))) : DB X a :=
  Tab.make (v := fun x i => truth (code.symm i ∈ a x)) s fun r _ c => g r _ (.decode c.big)
theorem get {i : ∀ x, I x} (h : DB X a) (s : Len X I) (c : Idx X i) :
    Test X (fun x => i x ∈ a x) := by
  have v : Tab X (fun x (j : Fin (size (I x))) => truth (code.symm j ∈ a x)) := h
  exact (v.get (j := fun x => code (i x)) (c.small s)).eq fun _ => by simp
theorem card [∀ x, Fintype (I x)] (h : DB X a) (s : Len X I) :
    Count X (fun x => (a x).card) :=
  Count.card s fun r _ i => (h.onMap r).get (s.onMap r) i
end DB
end DNF.Uniform
