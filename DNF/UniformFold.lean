import DNF.UniformIndex

/-! Rank construction, population counts and bounded search. -/
namespace DNF.Uniform
open Numbered Data Finset
variable {X Y : Domain} {I : X → Type} [∀ x, Numbered (I x)] {n : X → ℕ}

theorem Num.sumFin {v : ∀ x, Fin (n x) → ℕ} (s : Count X n)
    (b : Poly X (fun x => Cost.lg (∑ i, v x i)))
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Count Y (fun y => (i y).val) →
      Num Y (fun y => v (r y) (i y))) :
    Num X (fun x => ∑ i, v x i) := by
  let u (x : X) (j : ℕ) := ∑ i : Fin (n x), if i.val < j then v x i else 0
  refine ⟨(Fast.up s (fun x j _ => num (u x j)) ?_ ?_).eq fun x => by simp [u],b⟩
  · apply Fast.zero.eq; intro x; simp [u]
  intro Y r i c prev
  have p : Num Y (fun y => u (r y) (i y).val) := by
    apply Num.bounded prev (b.onMap r)
    intro y
    exact lt_of_le_of_lt (sum_le_sum (fun _ _ => by split <;> simp)) (digits _)
  apply (p.add (g r i c)).code.eq
  intro y
  dsimp only [u]
  congr 1
  have a := sum_ite_eq (s := univ) (i y) (v (r y))
  rw [if_pos (mem_univ _)] at a
  conv_lhs => rhs; rw [← a]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i y = j
  · subst j; simp
  have : (i y).val ≠ j.val := mt Fin.ext e
  simp only [if_neg e,add_zero]
  exact if_congr (by omega) rfl rfl

theorem Idx.make {v : ∀ x, Fin (n x) → I x} (s : Count X n) (d : Rad X I)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Count Y (fun y => (i y).val) →
      Idx Y (fun y => v (r y) (i y))) : Idx X v := by
  let f (x : X) (j : Fin (n x)) := rank (v x j) * size (I x)^j.val
  have b : Poly X (fun x => Cost.lg (∑ i, f x i)) :=
    (d.pow s).bits.mono fun x => Cost.c2 ((code (v x)).isLt.trans_le (Cost.lg_bound _))
  exact Num.sumFin (v := f) s b fun r i c => (g r i c).val.mul ((d.onMap r).pow c)

theorem Count.card [∀ x, Fintype (I x)] {v : ∀ x, Finset (I x)} (s : Len X I)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      Test Y (fun y => i y ∈ v (r y))) : Count X (fun x => (v x).card) := by
  classical
  let f (x : X) (i : Fin (size (I x))) := if Numbered.code.symm i ∈ v x then 1 else 0
  have e (x) : (∑ i, f x i) = (v x).card := by
    unfold f
    rw [Equiv.sum_comp Numbered.code.symm (fun j => if j ∈ v x then (1:ℕ) else 0),
      ← card_filter]
    simp
  have b := s.bound.mono (b := fun x => (v x).card) fun x =>
    (card_le_univ _).trans_eq (count _).symm
  have t := Num.sumFin (v := f) s (b.mono fun x => by rw [e]; exact Cost.lg_le _)
    fun r _ i => (g r _ (.decode i.big)).asNum.big
  exact (t.eq e).count b

theorem Idx.find {v : ∀ x, I x} (s : Len X I)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      Test Y (fun y => v (r y) = i y)) : Idx X v := by
  let w (x : X) (j : ℕ) := if rank (v x) < j then rank (v x) else 0
  apply Idx.ofCode s.big
  apply (Fast.up s (fun x j _ => num (w x j)) ?_ ?_).eq
    fun x => by simp [w,rank,(code (v x)).isLt]
  · exact Fast.zero.eq fun _ => by simp [w]
  intro Y r i c prev
  let a := fun y => (code (I := I (r y))).symm (i y)
  have j : Idx Y a := .decode c.big
  have t := (g r a j).iff (q := fun y => rank (v (r y)) = (i y).val)
    fun _ => by simp [a,rank,Equiv.eq_symm_apply,Fin.val_inj]
  apply (t.cond c.code prev).eq
  intro y; dsimp only [w]
  split_ifs <;> first | rfl | (congr 1; omega)

theorem Idx.least {v : ∀ x, I x} (s : Len X I)
    (p : ∀ x, I x → Prop) (ok : ∀ x, p x (v x))
    (first : ∀ x i, p x i → rank (v x) ≤ rank i)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
      Test Y (fun y => p (r y) (i y))) : Idx X v := by
  apply Idx.find s
  intro Y r i c
  have a := Test.forallIdx (p := fun y j => p (r y) j → rank (i y) ≤ rank j) (s.onMap r)
    fun t _ d => (g (r.comp t) _ d).imp ((c.onMap t).val.le d.val)
  apply ((g r i c).and a).iff
  intro y
  exact ⟨fun z => code.injective (Fin.ext (le_antisymm (first _ _ z.1) (z.2 _ (ok _)))),
    fun e => by dsimp only; rw [← e]; exact ⟨ok _,first _⟩⟩

theorem Test.bitEq {u v : X → Bool} (a : Test X (fun x => u x = true))
    (b : Test X (fun x => v x = true)) : Test X (fun x => u x = v x) :=
  (a.same b).iff fun _ => Bool.eq_iff_iff.symm

theorem Test.xor {u v : X → Bool} (a : Test X (fun x => u x = true))
    (b : Test X (fun x => v x = true)) : Test X (fun x => Bool.xor (u x) (v x) = true) :=
  (a.bitEq b).not.iff fun x => by cases u x <;> cases v x <;> decide

theorem Test.dec {p : X → Prop} [∀ x, Decidable (p x)] (h : Test X p) :
    Idx X (fun x => decide (p x)) := Idx.ofBool (h.iff fun _ => decide_eq_true_iff.symm)

theorem Idx.ite {p : X → Prop} [∀ x, Decidable (p x)] {a b : ∀ x, I x}
    (t : Test X p) (h : Idx X a) (g : Idx X b) :
    Idx X (fun x => if p x then a x else b x) :=
  (t.select h.val g.val).eq fun _ => by dsimp only; split <;> rfl
end DNF.Uniform
