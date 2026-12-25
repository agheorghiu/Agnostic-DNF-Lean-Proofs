import DNF.UniformArray

/-! Encode a finite object by its mixed-radix rank. Splitting or
indexing a random tape never enumerates its space of possible values. -/
namespace DNF.Uniform
open Data Numbered
variable {X Y : Domain} {I J : X → Type} [∀ x, Numbered (I x)] [∀ x, Numbered (J x)]
  {n : X → ℕ}

abbrev rank {A : Type} [Numbered A] (i : A) := (code i).val
def Idx (X : Domain) {I : X → Type} [∀ x, Numbered (I x)] (i : ∀ x, I x) :=
  Num X (fun x => rank (i x))

abbrev Rad (X : Domain) (I : X → Type) [∀ x, Numbered (I x)] :=
  Num X (fun x => size (I x))
abbrev Len (X : Domain) (I : X → Type) [∀ x, Numbered (I x)] :=
  Count X (fun x => size (I x))

theorem Num.prod (h : Rad X I) (g : Rad X J) : Rad X (fun x => I x × J x) := h.mul g
theorem Num.sum (h : Rad X I) (g : Rad X J) : Rad X (fun x => I x ⊕ J x) := h.add g
theorem Num.opt (h : Rad X I) : Rad X (fun x => Option (I x)) := h.succ
theorem Num.arr (h : Rad X I) (g : Count X n) : Rad X (fun x => Fin (n x) → I x) := h.pow g
theorem Count.word (g : Count X n) : Rad X (fun x => Restriction.Word (n x)) :=
  (Num.const 2).pow g

namespace Idx
variable {i j : ∀ x, I x}
theorem val (h : Idx X i) : Num X (fun x => rank (i x)) := h
theorem codeFast (h : Idx X i) : Fast X (fun x => num (rank (i x))) := h.val.code
theorem ofCode (h : Rad X I) (e : Fast X (fun x => num (rank (i x)))) : Idx X i :=
  h.smaller e fun _ => (code _).isLt.le
theorem onMap (h : Idx X i) (r : Map Y X) : Idx Y (fun y => i (r y)) := h.val.onMap r
theorem eq (h : Idx X i) (e : ∀ x, i x = j x) : Idx X j := funext e ▸ h
theorem small (h : Idx X i) (g : Len X I) : Count X (fun x => rank (i x)) :=
  h.val.count (g.bound.mono fun _ => (code _).isLt.le)
theorem equal (h : Idx X i) (g : Idx X j) : Test X (fun x => i x = j x) :=
  (h.val.equal g.val).iff fun _ => Fin.val_inj.trans code.injective.eq_iff
theorem decode {j : ∀ x, Fin (size (I x))} (h : Num X (fun x => (j x).val)) :
    Idx X (fun x => (code (I := I x)).symm (j x)) :=
  h.eq fun _ => by simp [rank]
theorem fin {j : ∀ x, Fin (n x)} (h : Num X (fun x => (j x).val)) : Idx X j := h
theorem index {j : ∀ x, Fin (n x)} (h : Idx X j) (g : Count X n) :
    Count X (fun x => (j x).val) := h.small g

theorem pair {j : ∀ x, J x} (h : Idx X i) (g : Idx X j) (s : Rad X J) :
    Idx X (fun x => (i x,j x)) := g.val.add (s.mul h.val)
theorem left {v : ∀ x, I x × J x} (h : Idx X v) (s : Rad X J) :
    Idx X (fun x => (v x).1) := by
  apply (h.val.div s).eq
  intro x
  change (rank (v x).2 + size (J x) * rank (v x).1) / size (J x) = _
  have l := (code (v x).2).isLt
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt l),Nat.div_eq_of_lt l,zero_add]
theorem right {v : ∀ x, I x × J x} (h : Idx X v) (s : Rad X J) :
    Idx X (fun x => (v x).2) := by
  apply (h.val.mod s).eq
  intro x
  change (rank (v x).2 + size (J x) * rank (v x).1) % size (J x) = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (code _).isLt]

theorem inl (h : Idx X i) (J : X → Type) [∀ x, Numbered (J x)] :
    Idx X (fun x => Sum.inl (β := J x) (i x)) := h
theorem inr {j : ∀ x, J x} (h : Idx X j) (s : Rad X I) :
    Idx X (fun x => Sum.inr (α := I x) (j x)) := s.add h.val
theorem none (I : X → Type) [∀ x, Numbered (I x)] :
    Idx X (fun x => (Option.none : Option (I x))) := Num.const 0
theorem some (h : Idx X i) : Idx X (fun x => Option.some (i x)) := by
  apply h.val.succ.eq; intro x
  change _ = ((finSuccEquiv _).symm (Option.some (code (i x)))).val
  rw [finSuccEquiv_symm_some]; rfl

theorem bool {v : X → Bool} (h : Idx X v) : Test X (fun x => v x = true) := by
  apply Test.ofBit
  apply h.codeFast.eq; intro x
  change num (finTwoEquiv.symm (v x)).val = _
  cases v x <;> rfl
theorem ofBool {v : X → Bool} (h : Test X (fun x => v x = true)) : Idx X v := by
  refine ofCode (Num.const 2) (h.bitCode.eq ?_)
  intro x
  change _ = num (finTwoEquiv.symm (v x)).val
  cases v x <;> rfl
theorem bit (b : Bool) : Idx X (fun _ => b) := Num.const _

theorem get {v : ∀ x, Fin (n x) → I x} {j : ∀ x, Fin (n x)}
    (h : Idx X v) (s : Rad X I) (g : Count X (fun x => (j x).val)) :
    Idx X (fun x => v x (j x)) := by
  apply ((h.val.div (s.pow g)).mod s).eq
  intro x
  let f (k : Fin (n x)) := code (v x k)
  exact congrArg (fun u => (u (j x)).val) (finFunctionFinEquiv.symm_apply_apply f)

theorem sample [∀ x, Nonempty (I x)] {z : ∀ x, Restriction.Word (Run.bits (I x))}
    (s : Rad X I) (h : Idx X z) : Idx X (fun x => Run.sampleBits (I x) (z x)) := by
  apply ofCode s
  apply (((Num.const 2).pow s.clog).equal s).cases
  · intro Y r e
    exact (h.onMap r).codeFast.eq fun y => by
      simp only [Run.sampleBits,Run.bits,dif_pos (e y),rank,Equiv.apply_symm_apply]; rfl
  · intro Y r e
    exact Fast.zero.eq fun y => by
      simp only [Run.sampleBits,Run.bits,dif_neg (e y),Run.firstIndex,rank,Equiv.apply_symm_apply]
end Idx

theorem Fast.bySum {v : ∀ x, I x ⊕ J x} {a : X → Data} (h : Idx X v) (s : Rad X I)
    (l : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      (∀ y, v (r y) = .inl (i y)) → Fast Y (fun y => a (r y)))
    (k : ∀ {Y} (r : Map Y X) (j : ∀ y, J (r y)), Idx Y j →
      (∀ y, v (r y) = .inr (j y)) → Fast Y (fun y => a (r y))) : Fast X a := by
  classical
  apply (h.val.lt s).cases
  · intro Y r t
    have u (y : Y) : ∃ i, v (r y) = .inl i := by
      have b := t y
      cases e : v (r y) with
      | inl i => exact ⟨_,rfl⟩
      | inr j => rw [e] at b; exact (Nat.not_lt_of_le (Nat.le_add_right _ _) b).elim
    choose i hi using u
    exact l r i ((h.val.onMap r).eq fun y => by rw [hi]; rfl) hi
  intro Y r t
  have u (y : Y) : ∃ j, v (r y) = .inr j := by
    have b := t y
    cases e : v (r y) with
    | inr j => exact ⟨_,rfl⟩
    | inl i => rw [e] at b; exact (b (code i).isLt).elim
  choose j hj using u
  refine k r j (((h.val.sub s).onMap r).eq fun y => ?_) hj
  rw [hj]; exact Nat.add_sub_cancel_left _ _

theorem Fast.byOpt {v : ∀ x, Option (I x)} {a : X → Data} (h : Idx X v)
    (l : ∀ {Y} (r : Map Y X), (∀ y, v (r y) = none) → Fast Y (fun y => a (r y)))
    (k : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      (∀ y, v (r y) = some (i y)) → Fast Y (fun y => a (r y))) : Fast X a := by
  classical
  apply (h.equal (.none I)).cases l
  intro Y r t
  choose i hi using fun y => Option.ne_none_iff_exists'.mp (t y)
  refine k r i (((h.val.sub (.const 1)).onMap r).eq fun y => ?_) hi
  rw [hi]
  change ((finSuccEquiv _).symm (some (code (i y)))).val - 1 = _
  rw [finSuccEquiv_symm_some]; rfl

theorem Fast.forIdx {B : X → Type} (s : Len X I) (f : ∀ x, I x → B x → B x)
    (z : ∀ x, B x) (e : ∀ x, B x → Data) (init : Fast X (fun x => e x (z x)))
    (step : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      ∀ u : ∀ y, B (r y), Fast Y (fun y => e (r y) (u y)) →
      Fast Y (fun y => e (r y) (f (r y) (i y) (u y)))) :
    Fast X (fun x => e x ((enumerate (I x)).foldr (f x) (z x))) :=
  Fast.foldr _ s (fun _ => code.symm) f z e init fun r _ c => step r _ (.decode c.big)

theorem Test.forallIdx {p : ∀ x, I x → Prop} (s : Len X I)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      Test Y (fun y => p (r y) (i y))) : Test X (fun x => ∀ i, p x i) :=
  (Test.all (p := fun x j => p x (code.symm j)) s fun r _ c => g r _ (.decode c.big)).iff
    fun _ => code.symm.surjective.forall.symm

theorem Test.existsIdx {p : ∀ x, I x → Prop} (s : Len X I)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      Test Y (fun y => p (r y) (i y))) : Test X (fun x => ∃ i, p x i) :=
  (Test.forallIdx (p := fun x i => ¬p x i) s fun r i c => (g r i c).not).not.iff
    fun _ => by simp
end DNF.Uniform
