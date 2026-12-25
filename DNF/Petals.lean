import DNF.Packing

/-! Priorities and the two branches. Original clauses are introduced
one at a time, only when every layer is quiet. Thus the whole current
family, including those original clauses, satisfies the packing bound. -/
noncomputable section
open Finset
namespace DNF.Sparse
open Restriction
variable {n D j : ℕ} {F G : Family n} {T H : Clause n}

theorem hit_sub (s : H ⊆ T) {x} (h : hit T x) : hit H x := fun a ha => h a (s ha)

theorem swap_in (F G : Family n) (x : Word n) :
    avoids (put F G) x ↔ avoids F x ∧ avoids G x := by
  constructor
  · intro h
    refine ⟨fun T ht hx => ?_,fun _ hg => h _ (mem_union_right _ hg)⟩
    by_cases k : ∃ H ∈ G, H ⊆ T
    · obtain ⟨H,hh,sub⟩ := k
      exact h _ (mem_union_right _ hh) (hit_sub sub hx)
    · exact h _ (mem_union_left _ (mem_filter.mpr ⟨ht,k⟩)) hx
  · rintro ⟨a,b⟩ T ht
    exact (mem_union.mp ht).elim (fun u => a _ (mem_filter.mp u).1) (b _)

theorem swap_one (F : Family n) (T : Clause n) (x : Word n) :
    avoids (put F {T}) x ↔ avoids F x ∧ ¬hit T x := by
  rw [swap_in]; simp [avoids]

theorem singleton (hd : 1 ≤ D) (h : Good D F) (v : Valid D T) (q : Quiet D F T.card)
    (fresh : ∀ H ∈ F, ¬H ⊆ T) :
    Good D (put F {T}) ∧ mass D F + z D D/2 ≤ mass D (put F {T}) := by
  have a : ∀ H ∈ ({T} : Family n), Valid D H := by simpa using v
  have b : ∀ H ∈ ({T} : Family n), ∀ P ∈ F, ¬P ⊆ H := by simpa using fresh
  refine ⟨insert_good h hd a b (j := T.card) (by simp) q (single_quiet hd _),?_⟩
  refine le_trans ?_ (new_mass h hd a b)
  simp only [mass,sum_singleton]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (zm hd v.2.1) (by norm_num))

structure Core (D : ℕ) (F : Family n) (j : ℕ) (H : Clause n) : Prop where
  lo : 0 < H.card
  hi : H.card < j
  full : quota D H.card < atWidth D F H j
  first : ∀ i < j, Quiet D F i
  last : ∀ A : Clause n, H.card < A.card → A.card < j → atWidth D F A j ≤ quota D A.card

theorem find (bad : ¬∀ i, Quiet D F i) : ∃ j H, Core D F j H := by
  classical
  push_neg at bad
  let j := Nat.find bad
  have h : ¬Quiet D F j := Nat.find_spec bad
  let S := univ.filter fun H : Clause n => 0 < H.card ∧ H.card < j ∧
    quota D H.card < atWidth D F H j
  have he : S.Nonempty := by
    unfold Quiet at h
    push_neg at h
    obtain ⟨H,hH⟩ := h
    exact ⟨H,mem_filter.mpr ⟨mem_univ _,hH⟩⟩
  obtain ⟨H,hm,hl⟩ := exists_max_image S Finset.card he
  obtain ⟨lo,hi,hf⟩ := (mem_filter.mp hm).2
  refine ⟨j,H,lo,hi,hf,fun i k => not_not.mp (Nat.find_min bad k),?_⟩
  intro A a b
  exact le_of_not_gt fun e => not_le.mpr a (hl A (mem_filter.mpr ⟨mem_univ _,by omega,b,e⟩))

def petals (F : Family n) (j : ℕ) (H : Clause n) :=
  (star (level F j) H).image (fun T => T \ H)

theorem mem_petal {P : Clause n} : P ∈ petals F j H ↔
    ∃ T, (T ∈ F ∧ T.card = j ∧ H ⊆ T) ∧ T \ H = P := by
  simp only [petals,mem_image,mem_at]

namespace Core
variable (c : Core D F j H)
include c

theorem member (hd : 1 ≤ D) : ∃ T ∈ F, T.card = j ∧ H ⊆ T := by
  have a := (qp hd _).trans c.full
  rw [amount] at a
  have b : 0 < (star (level F j) H).card := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,zero_mul] at a
    exact lt_irrefl _ a
  obtain ⟨T,ht⟩ := card_pos.mp b
  exact ⟨T,mem_at.mp ht⟩

theorem head (hd : 1 ≤ D) (h : Good D F) :
    Valid D H ∧ j ≤ D ∧ (∀ A ∈ F, ¬A ⊆ H) := by
  obtain ⟨T,ht,e,sub⟩ := c.member hd
  obtain ⟨_,le,x,hx⟩ := h.valid _ ht
  have lt := c.hi
  refine ⟨⟨c.lo,by omega,x,hit_sub sub hx⟩,by omega,?_⟩
  intro A ha s
  have eq := h.anti _ ht _ ha (s.trans sub)
  have := card_le_card s
  subst A; omega

theorem left (hd : 1 ≤ D) (h : Good D F) :
    Good D (put F {H}) ∧ mass D F + z D D/2 ≤ mass D (put F {H}) :=
  singleton hd h (c.head hd h).1 (c.first _ c.hi) (c.head hd h).2.2

omit c in
theorem sizes (T) (ht : T ∈ petals F j H) : T.card = j-H.card := by
  obtain ⟨P,⟨_,e,s⟩,rfl⟩ := mem_petal.mp ht
  have := card_sdiff_add_card_eq_card s
  omega

theorem quiet (hd : 1 ≤ D) : Quiet D (petals F j H) (j-H.card) := by
  intro A lo hi
  let P := star (level (petals F j H) (j-H.card)) A
  by_cases hp : P.Nonempty
  · obtain ⟨T,ht⟩ := hp
    obtain ⟨ht,_,sub⟩ := mem_at.mp ht
    obtain ⟨B,_,eq⟩ := mem_petal.mp ht
    have dis : Disjoint H A := disjoint_sdiff.mono_right (sub.trans eq.ge)
    have e := card_union_of_disjoint dis
    have k := c.last (H ∪ A) (by omega) (by omega)
    have subset : P ⊆ (star (level F j) (H ∪ A)).image (fun T => T \ H) := by
      intro R hr
      obtain ⟨hr,_,s⟩ := mem_at.mp hr
      obtain ⟨Q,⟨hf,b,o⟩,rfl⟩ := mem_petal.mp hr
      exact mem_image.mpr ⟨Q,mem_at.mpr ⟨hf,b,union_subset o (s.trans sdiff_subset)⟩,rfl⟩
    have le := (card_le_card subset).trans card_image_le
    have mul := mul_le_mul_of_nonneg_right k (pow_nonneg (pos hd).le H.card)
    rw [amount,quota,e,div_mul_eq_mul_div,step hd,mul_assoc,
      show z D j * base D^H.card = z D (j-H.card) by
        simpa only [Nat.add_sub_of_le c.hi.le] using step hd H.card (j-H.card)] at mul
    rw [amount]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (zp hd _).le).trans mul
  · have e := not_nonempty_iff_eq_empty.mp hp
    change mass D P ≤ _
    rw [e]; simpa [mass] using (qp hd A.card).le

theorem gain (hd : 1 ≤ D) : base D/(8*D) ≤ mass D (petals F j H) := by
  have eq : (petals F j H).card = (star (level F j) H).card := by
    apply card_image_of_injOn
    intro T ht R hr e
    exact (sdiff_union_of_subset (mem_at.mp ht).2.2).symm.trans
      ((congrArg (fun X => X ∪ H) e).trans (sdiff_union_of_subset (mem_at.mp hr).2.2))
  rw [whole _ _ _ (sizes (j := j) (H := H) (F := F)),eq]
  have mul := mul_le_mul_of_nonneg_right c.full.le (pow_nonneg (pos hd).le H.card)
  rw [amount,quota,div_mul_eq_mul_div,show z D H.card * base D^H.card = base D by
    simpa [z] using step hd H.card 0,mul_assoc,
    show z D j * base D^H.card = z D (j-H.card) by
      simpa only [Nat.add_sub_of_le c.hi.le] using step hd H.card (j-H.card)] at mul
  exact mul

theorem right (hd : 1 ≤ D) (h : Good D F) :
    Good D (put F (petals F j H)) ∧
    mass D F + base D/(16*D) ≤ mass D (put F (petals F j H)) := by
  have lo := c.lo
  have hi := c.hi
  have v (P) (hp : P ∈ petals F j H) : Valid D P := by
    have e := sizes P hp
    obtain ⟨T,⟨ht,eq,_⟩,rfl⟩ := mem_petal.mp hp
    obtain ⟨_,le,x,hx⟩ := h.valid _ ht
    exact ⟨by omega,by omega,x,hit_sub sdiff_subset hx⟩
  have a (P) (hp : P ∈ petals F j H) (B) (hb : B ∈ F) (s : B ⊆ P) : False := by
    have le := (card_le_card s).trans_eq (sizes P hp)
    obtain ⟨T,⟨ht,eq,_⟩,rfl⟩ := mem_petal.mp hp
    have k := h.anti _ ht _ hb (s.trans sdiff_subset)
    rw [k] at le; omega
  refine ⟨insert_good h hd v a sizes (c.first _ (by omega)) (c.quiet hd),?_⟩
  refine le_trans ?_ (new_mass h hd v a)
  rw [show base D/(16*D) = base D/(8*D)/2 by ring]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (c.gain hd) (by norm_num))

omit c in
theorem right_eq {x : Word n} (hx : hit H x) :
    avoids (put F (petals F j H)) x ↔ avoids F x := by
  rw [swap_in]
  refine ⟨And.left,fun a => ⟨a,?_⟩⟩
  intro T ht e
  obtain ⟨P,⟨hp,_,s⟩,rfl⟩ := mem_petal.mp ht
  exact a P hp fun i hi => if l : i ∈ H then hx i l else e i (mem_sdiff.mpr ⟨hi,l⟩)

end Core
end DNF.Sparse
