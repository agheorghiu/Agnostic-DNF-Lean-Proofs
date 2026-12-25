import DNF.Assembly
import DNF.DrawBounds

/-! Proper parity learning with a single circuit per public parameter
tuple. The fallback search also works when no bucket was sampled. -/
noncomputable section
namespace DNF.Parity
open Arithmetic Restriction Bucket Finset
variable {X : Type} {S : Set (X → ℝ)} {n r R J m N : ℕ} {ε δ : ℝ}

abbrev Locations (n r : ℕ) (ε : ℝ) :=
  Fin (repetitions (ε/4) (1/8)) × Position (plan n r (ε/4))

theorem selectSupport (h : Room n r J N m R ε) (w : X → Fin J → Round n r ε)
    (s : ∀ j, Bits S R 49 (fun x => raw (w x) j)) (i : Option (Slot n r J ε)) :
    Bits S R 76 (fun x => entry (w x) i) := by
  letI : Fact (4 ≤ R) := ⟨h.base⟩
  have ne (e : Edge n r J ε) : Bits S R 49 (fun x => neighbor (w x) e) := by
    intro a
    rcases e with _|⟨j,k⟩
    · exact (fixed (R := R) (Walsh.cube n).dc a).up (by decide)
    · by_cases he : a = k
      · refine ((Small.lit (R := R) 1 Fits.one).up (show 0 ≤ 49 by decide)).rewire ?_
        intro x; subst a; simp [neighbor]
      · simpa only [neighbor,Function.update_of_ne he] using s j a
  have cost (e) : Small S R 59 (fun x => skip (w x) e) :=
    ((short_test (ne e) h.dimension r).both
      (Small.any h.slots (fun j => same_word (s j) (ne e) h.dimension)).compl).compl
  let u (x : X) := i.elim (fallback (w x)) (raw (w x))
  have sh : Bits S R 69 u := by
    intro a
    cases i with
    | none =>
      exact Small.select h.edges (idx := fun x => best (skip (w x)))
        (u := fun x j => event (neighbor (w x) j a = true)) (Small.choose h.edges cost)
        (fun j => ne j a)
    | some j => exact (s j a).up (by decide)
  intro a
  refine ((short_test sh h.dimension r).mux (sh a) (fixed (Walsh.cube n).dc a)).rewire ?_
  intro x
  change _ = event (clean r (u x) a = true)
  unfold clean
  split <;> rfl

theorem deviceAux [NeZero m] (signed : Bool) (h : Room n r J N m R ε)
    (hj : J ≤ R) (hi : Fintype.card (Locations n r ε) ≤ R)
    (hq : bins r ≤ R) (hl : repetitions (ε/4) (1/8) ≤ R) :
    Dynamic.Compiles R (J*(Fintype.card (Locations n r ε)*m^2)+N) id
      (fun y : Score (Word n) => train signed y r ε m J N) := by
  letI : Fact (4 ≤ R) := ⟨h.base⟩
  let P := plan n r (ε/4)
  have samp := ((Dynamic.affine P ⟨_,rfl⟩ hq h.dimension h.transform).array _).up
    (show repetitions (ε/4) (1/8)*R^4 ≤ R^15 from Dynamic.times_le hl
      (Nat.pow_le_pow_right (by have := h.base; omega) (by decide)))
  simp_rw [nonadaptive]
  apply Dynamic.assemble (sites P) (uniform (Tapes n r ε)) (observe (m := m))
    (fun v => DNF.select (choice signed v)) samp (sites_uniform P)
    (fun c j => Dynamic.grow ((c j.1).sites j.2) (by decide)) hj h.checks h.dimension _ id
  intro X S t u data z ht hu hr hw hz
  let w (x : X) (i : Fin J) :=
    observe (m := m) (t x i) (Oracle.dedup (sites P) (t x i) ((data x).1 i))
  have val (i : Fin J) (j : Locations n r ε) :
      Small S R 36 (fun x => (w x i).1.val (sites P (t x i) j)) := by
    have mem (x) : sites P (t x i) j ∈ touched (t x i) := mem_image_of_mem _ (mem_univ j)
    simp only [w,observe,Oracle.fill,dif_pos (mem _),uniform]
    exact (Small.sum (by simpa using h.empirical) (Dynamic.dedupCost (sites P) hi h.dimension
      (t := fun x => t x i) (fun j => Dynamic.grow ((ht i j.1).sites j.2) (by decide))
      (fun x => (data x).1 i) (hr i) j)).two .div
        (.lit (Fintype.card (Fin (m^2))) (natural (by simpa using h.empirical)))
  have s (j : Slot n r J ε) : Bits S R 49 (fun x => raw (w x) j) :=
    Dynamic.decode (ht j.1 j.2.1) (Set.Subset.refl _) h.address hq h.transform
      (v := fun x i z => (w x j.1).1.val (sites P (t x j.1) (j.2.1,i,z)))
      (fun i z => val j.1 (j.2.1,i,z)) j.2.2
  apply Dynamic.validateCost h.choices h.checks (fun x => choice signed (w x)) u
    (fun x => (data x).2) z _ hu hw hz
  intro i p hp
  have q := Arithmetic.parity (selectSupport h w s i.1) hp h.dimension
  simp only [choice,parity]
  split
  · exact (q.one .neg).up (by decide)
  · exact q.up (by decide)

open Cost
theorem device (n r : ℕ) (signed : Bool) (he : 0 < ε) (hd : 0 < δ) :
    Dynamic.Compiles (base n r ε δ) (batchSize n r ε δ) id
      (fun y : Score (Word n) => train signed y r ε (repeats ε) (Threshold.trials δ)
        (tests n r ε δ)) := by
  have h := budget n r he hd
  have j : Threshold.trials δ ≤ base n r ε δ := grow (validation_trials
    (by norm_num : (0:ℝ)<3/4) (by norm_num : 1/(3/4:ℝ) ≤ 2^1) hd) (by omega)
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have q : batchSize n r ε δ ≤ base n r ε δ := grow (query_bound n r he hd) (by omega)
  have i : Fintype.card (Locations n r ε) ≤ base n r ε δ :=
    (Nat.le_mul_of_pos_right (Fintype.card (Locations n r ε)) (pow_pos (NeZero.pos (repeats ε)) 2)).trans
      ((Nat.le_mul_of_pos_left _ (NeZero.pos (Threshold.trials δ))).trans
        ((Nat.le_add_right _ _).trans q))
  have a : repetitions (ε/4) (1/8) ≤ Fintype.card (Locations n r ε) := by
    unfold Locations
    rw [Bucket.queries]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _))
  exact deviceAux signed h j i (grow (Dynamic.bin_bound (lg_bound r)) (by omega)) (a.trans i)

end DNF.Parity
