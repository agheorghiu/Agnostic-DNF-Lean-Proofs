import DNF.Dictionary
import DNF.Sparse

/-! A CNF with at most `k` literal occurrences is present in the same
library as the short descriptions, even when variables are repeated. -/
noncomputable section
open Finset
namespace DNF.Naming
open Restriction Description Local
variable {n k l : ℕ}

abbrev Occ (C : List (Pattern n)) := Σ j : Fin C.length, (C.get j).vars

theorem occurrences (C : List (Pattern n)) : Fintype.card (Occ C) = Sparse.length C := by
  simp only [Occ,Fintype.card_sigma,Fintype.card_coe,Sparse.length]
  rw [← List.sum_ofFn]
  congr 1
  exact (List.map_ofFn (f := C.get) (g := fun t => t.vars.card)).symm.trans
    (by rw [List.ofFn_get])

theorem encode_cnf (hk : 1 ≤ k) (C : List (Pattern n)) (hc : Sparse.length C ≤ k) :
    Encoded (all n k) (cnf C) := by
  classical
  have h (x) := cnf_event C x
  by_cases empty : ∃ t ∈ C, t.vars = ∅
  · obtain ⟨t,ht,he⟩ := empty
    refine ⟨.inr ⟨⟨0,hk⟩,none⟩,fun _ => .inl false,?_⟩
    funext x
    have no : ¬satisfies C x := fun s => s t ht (by simp [Pattern.holds,he])
    simp [h,no,all,book]
  push_neg at empty
  have nonempty (j : Fin C.length) : (C.get j).vars.Nonempty :=
    nonempty_iff_ne_empty.mpr (empty _ (List.get_mem C j))
  have len : C.length ≤ k := by
    have le := sum_le_sum (s := univ) fun (j : Fin C.length) _ =>
      show 1 ≤ (C.get j).vars.card from card_pos.mpr (nonempty j)
    rw [← occurrences,Fintype.card_sigma] at hc
    simp only [Fintype.card_coe] at hc
    simpa using le.trans hc
  obtain ⟨u,hu⟩ := slots (show (univ : Finset (Occ C)).card ≤ k by
    rw [card_univ,occurrences]; exact hc)
  let tag := fun j : Fin C.length => j.castLE len
  let enc := fun i : Occ C => (tag i.1, !((C.get i.1).val i.2.val))
  let v : Raw k := fun i => (u i).map enc
  let w : Wire k n := fun i => ((u i).map (fun j => Sum.inr j.2.val)).getD (.inl false)
  have lookup (i) (a : Occ C) (ha : u i = some a) (x : Word n) :
      v i = some (enc a) ∧ input w x i = x a.2.val := by simp [v,w,input,ha]
  have use (j : Fin C.length) (p : Fin n) (hp : p ∈ (C.get j).vars) :
      ∃ i, u i = some ⟨j,⟨p,hp⟩⟩ := (hu _).mp (mem_univ _)
  have match_iff (x) : raw v (input w x) = true ↔ satisfies C x := by
    simp only [raw,decide_eq_true_eq]
    constructor
    · intro a T ht holds
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
      obtain ⟨p,hp⟩ := nonempty j
      obtain ⟨i,hi⟩ := use j p hp
      obtain ⟨i,he⟩ := a (tag j) ⟨i,_,(lookup _ _ hi x).1⟩
      cases hi : u i with
      | none => simp [v,hi] at he
      | some o =>
        obtain ⟨y,z⟩ := lookup _ _ hi x
        rw [y,z] at he
        have e := Option.some.inj he
        have eq : o.1 = j := Fin.ext (congrArg (fun g => g.1.val) e)
        subst j
        have b := congrArg Prod.snd e
        simp [enc,holds _ o.2.property] at b
    · rintro a j ⟨i,b,he⟩
      cases hi : u i with
      | none => simp [v,hi] at he
      | some o =>
        rw [(lookup _ _ hi x).1] at he
        have eq : tag o.1 = j := congrArg Prod.fst (Option.some.inj he)
        have no := a _ (List.get_mem C o.1)
        unfold Pattern.holds at no
        push_neg at no
        obtain ⟨p,hp,ne⟩ := no
        obtain ⟨i,hi⟩ := use o.1 p hp
        obtain ⟨y,z⟩ := lookup i _ hi x
        refine ⟨i,?_⟩
        rw [y,z,← eq]
        have e : (!((C.get o.1).val p)) = x p := by
          revert ne
          cases (C.get o.1).val p <;> cases x p <;> decide
        simp only [enc,e]
  have eq : cnf C = fun x => event (raw v (input w x) = true) := by
    funext x; rw [h,match_iff]
  rw [eq]; exact ordinary _ _

theorem all_tests (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) {h : Word n → ℝ} (hh : Bounded h) :
    (tape n k l).prob (fun a => ¬(
      (∀ d, 1 ≤ d → d ≤ k → ∀ Q, Short (canonical n d) k Q →
        |corr (h-a.run h) (fun x => event (Q x))| ≤ tol l) ∧
      (∀ C, Sparse.length C ≤ k → |corr (h-a.run h) (cnf C)| ≤ tol l) ∧
      Line.Calibrated (tol l) h a)) ≤ tol l := by
  refine le_trans ?_ (local_line hk hl hh)
  exact Law.prob_mono _ fun a bad pass => bad ⟨
    fun _ hd le _ hq => pass.1 _ (short_test hd le hq),
    fun C hc => pass.1 _ (encode_cnf hk C hc),pass.2⟩

end DNF.Naming
