import DNF.Paths

/-! Counting and pruning all leaves together, even when different nodes
use different lists. This file also identifies a CNF's real-valued product
with the indicator of its satisfying set. -/
noncomputable section
open Finset Real
namespace DNF.Description
open Restriction
variable {n D u : ℕ} {F P : Region n} {O : Order n D} {C : List (Pattern n)}

theorem cnf_event (C : List (Pattern n)) (x : Word n) :
    cnf C x = event (satisfies C x) := by
  induction C with
  | nil => simp [cnf, satisfies]
  | cons T C ih =>
    rw [cnf, ih, Pattern.clause]
    by_cases h : T.holds x <;> simp [satisfies,h]

private theorem fourth {p : ℝ} (hp : 0 ≤ p) :
    (p ^ (1/4:ℝ)) ^ (4:ℕ) = p := by
  rw [← Real.rpow_mul_natCast hp]
  norm_num

private theorem size_pow (u : ℕ) : ((8:ℝ)^(u/8))^4 ≤ ((2:ℝ)^u)^2 := by
  rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem large {p : ℝ} (hp : 0 ≤ p) (h : 1 ≤ p*2^(2*u)) :
    (8:ℝ)^(u/8) ≤ p^(1/4:ℝ)*2^u := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, fourth hp]
  rw [mul_comm 2 u, pow_mul] at h
  exact (size_pow u).trans (by
    have k := mul_le_mul_of_nonneg_right h (sq_nonneg ((2:ℝ)^u))
    linarith)

private theorem small {p : ℝ} (hp : 0 ≤ p) (h : p*2^(2*u) < 1) :
    2^u * (8:ℝ)^(u/8) * p ≤ p^(1/4:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, mul_pow, fourth hp]
  rw [mul_comm 2 u, pow_mul] at h
  calc
    _ ≤ ((2:ℝ)^u)^4 * ((2:ℝ)^u)^2 * p^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (size_pow u) (by positivity))
        (by positivity)
    _ = (p*((2:ℝ)^u)^2)^3 * p := by ring
    _ ≤ p := mul_le_of_le_one_left hp (pow_le_one₀ (by positivity) h.le)

open Classical
namespace Cover
variable {accept : Region n → Prop} (q : Cover C O u F P accept)

theorem disjoint (x : Word n) (i j : q.I) (hi : q.leaf i x) (hj : q.leaf j x) :
    i = j := by
  by_contra h
  exact q.separate i j h x x hi hj ⟨q.inside _ _ hi,q.inside _ _ hj⟩

theorem moment : ∑ i, (prob (q.leaf i))^(1/4:ℝ) ≤ (8:ℝ)^(u/8) := by
  let μ := law (β := 1/4) (by norm_num) (by norm_num) n
  let dec := fun (i : q.I) (r : Mask n) => (q.tag i).forced r ∧ useful (q.leaf i) r
  have uniq : ∑ i, μ.prob (dec i) ≤ 1 := by
    apply prob_disjoint
    rintro r i j ⟨hi,x,hx,ex⟩ ⟨hj,y,hy,ey⟩
    by_contra k
    exact q.separate i j k x y ex ey
      ⟨Pattern.forced_holds hi hy,Pattern.forced_holds hj hx⟩
  calc
    _ ≤ ∑ i, (8:ℝ)^(u/8) * μ.prob (dec i) := by
      apply sum_le_sum
      intro i _
      have decode : ∀ r, useful (q.leaf i) r → dec i ((q.tag i).fill r) := by
        rintro r ⟨x,hx,ex⟩
        exact ⟨Pattern.forced_fill _ _,x,Pattern.agree_fill (q.inside i x ex) hx,ex⟩
      refine (projection (by norm_num : (0:ℝ) < 1/4) (by norm_num) _).trans
        ((μ.prob_mono decode).trans ?_)
      have h := Pattern.fill_bound (by norm_num : (0:ℝ)<1/4) (by norm_num) (q.tag i) (dec i)
      rw [show (2:ℝ)/(1/4) = 8 by norm_num] at h
      have k := q.small i
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by norm_num) (by omega)) (μ.prob_nonneg _))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) uniq

def keep : Finset q.I := univ.filter fun i => ¬tiny u (q.leaf i)

theorem few : q.keep.card ≤ 2^u := by
  have hk : (0:ℝ) < 8^(u/8) := by positivity
  have hp (i : q.I) : 0 ≤ prob (q.leaf i) := Law.prob_nonneg _ _
  suffices (q.keep.card:ℝ) ≤ 2^u by exact_mod_cast this
  apply le_of_mul_le_mul_right _ hk
  calc
    _ = ∑ _i ∈ q.keep, (8:ℝ)^(u/8) := by simp
    _ ≤ ∑ i ∈ q.keep, (prob (q.leaf i))^(1/4:ℝ)*2^u :=
      sum_le_sum fun i hi => large (hp i) (le_of_not_gt (mem_filter.mp hi).2)
    _ ≤ ∑ i, (prob (q.leaf i))^(1/4:ℝ)*2^u := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (rpow_nonneg (hp i) _) (by positivity))
    _ ≤ _ := by rw [← sum_mul, mul_comm ((2:ℝ)^u)]
                exact mul_le_mul_of_nonneg_right q.moment (by positivity)

theorem loss : ∑ i ∈ q.keepᶜ, prob (q.leaf i) ≤ 1/2^u := by
  classical
  have hk : (0:ℝ) < 8^(u/8) := by positivity
  have hp (i : q.I) : 0 ≤ prob (q.leaf i) := Law.prob_nonneg _ _
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : (0:ℝ)<2^u) hk)
  calc
    _ = ∑ i ∈ q.keepᶜ, (2:ℝ)^u * 8^(u/8) * prob (q.leaf i) := mul_sum _ _ _
    _ ≤ ∑ i ∈ q.keepᶜ, (prob (q.leaf i))^(1/4:ℝ) := by
      apply sum_le_sum
      intro i hi
      have ht : tiny u (q.leaf i) := by simpa [keep] using hi
      exact Description.small (hp i) ht
    _ ≤ ∑ i, (prob (q.leaf i))^(1/4:ℝ) := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun i _ _ => rpow_nonneg (hp i) _)
    _ ≤ _ := q.moment.trans_eq (by
      rw [mul_comm ((2:ℝ)^u), mul_assoc, mul_div_cancel₀ _ (by positivity), mul_one])

theorem kept {i : q.I} (hi : i ∈ q.keep) :
    accept (q.leaf i) ∧ ∀ x, q.leaf i x → satisfies C x :=
  (q.final i).resolve_left (mem_filter.mp hi).2

theorem below_cnf (x : Word n) : ∑ i ∈ q.keep, event (q.leaf i x) ≤ cnf C x := by
  rw [cnf_event]
  by_cases hx : ∃ i ∈ q.keep, q.leaf i x
  · obtain ⟨i,hi,h⟩ := hx
    rw [sum_eq_single_of_mem i hi (fun j _ k => event_false fun hh => k (q.disjoint x j i hh h)),
      event_true h, event_true ((q.kept hi).2 x h)]
  push_neg at hx
  rw [sum_eq_zero (fun i hi => event_false (hx i hi))]
  exact event_nonneg _

theorem error (root : ∀ x, F x) :
    (uniform _).avg (fun x => cnf C x - ∑ i ∈ q.keep, event (q.leaf i x)) ≤ 1/2^u := by
  classical
  refine le_trans ?_ q.loss
  simp only [prob, prob_event]
  rw [← Law.sum]
  apply Law.mono
  intro x
  rw [sub_le_iff_le_add, add_comm, sum_add_sum_compl, cnf_event]
  by_cases hx : satisfies C x
  · obtain ⟨i,hi⟩ := q.cover x (root x) hx
    rw [event_true hx, ← event_true hi]
    exact single_le_sum (fun j _ => event_nonneg (q.leaf j x)) (mem_univ i)
  · rw [event_false hx]; exact sum_nonneg fun _ _ => event_nonneg _
end Cover

/-- Lemma 6.3. A test has a program of at most `a` nonterminal instructions,
charged `D` literal occurrences each. The named-variable bound is `Test.scope`. -/
theorem disjoint_descriptions (O : Order n D) (hd : 1 ≤ D) (hu : 16*D ≤ u)
    (C : List (Pattern n)) (hw : ∀ T ∈ C, T.vars.card ≤ D) :
    ∃ (m : ℕ) (Q : Fin m → Region n), m ≤ 2^u ∧
    (∀ i, Test O (lengthBound D u) (Q i)) ∧
    (∀ i j x, Q i x → Q j x → i = j) ∧
    (∀ x, ∑ i, event (Q i x) ≤ cnf C x) ∧
    (uniform _).avg (fun x => cnf C x - ∑ i, event (Q i x)) ≤ 1/2^u := by
  classical
  by_cases h : ∃ T ∈ C, T.vars = ∅
  · obtain ⟨T,hT,he⟩ := h
    have hz (x) : cnf C x = 0 := (cnf_event C x).trans
      (event_false fun hx => hx T hT (by simp [Pattern.holds,he]))
    refine ⟨0,Fin.elim0,by simp,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,?_⟩
    · simp [hz]
    · simp [hz, Law.const]
  push_neg at h
  have root : prob (fun _ : Word n => True) = 1 := by simp [prob, prob_event, Law.const]
  obtain ⟨q⟩ := partition (O := O) (P := fun _ => True) (S := ∅) (C := C)
    hd hu (fun T ht => ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr (h T ht)),hw T ht⟩)
    (cap D u) (by simp) Built.start (by simp [root]) (by simp [root]) (by simp)
    (by simp [cert]) (by simp)
  let e := (Fintype.equivFin q.keep).symm
  let Q := fun i => q.leaf (e i).val
  have eq (x) : ∑ i, event (Q i x) = ∑ i ∈ q.keep, event (q.leaf i x) := by
    rw [sum_subtype q.keep (fun i => Iff.rfl)]
    exact e.sum_comp (fun i => event (q.leaf i.val x))
  refine ⟨_,Q,by simpa using q.few,fun i => (q.kept (e i).property).1,?_,?_,?_⟩
  · intro i j x hi hj
    exact e.injective (Subtype.ext (q.disjoint x _ _ hi hj))
  · intro x; rw [eq]; exact q.below_cnf x
  · simp_rw [eq]; exact q.error fun _ => trivial

end DNF.Description
