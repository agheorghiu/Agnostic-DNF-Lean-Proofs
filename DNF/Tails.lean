import DNF.Shifts

/-! The elementary implications of Fourier concentration, entropy and
the low-degree moment estimates discussed in the introduction. The
external concentration hypotheses are explicit arguments. -/
noncomputable section
open Finset Real
namespace DNF.Walsh
variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  {ζ M : ℝ} {p : X → ℝ}

section
variable (W : Walsh X)

def partialSum (f : X → ℝ) (S : Finset X) (x : X) := ∑ s ∈ S, W.hat f s * W.χ s x

theorem partial_hat (f : X → ℝ) (S : Finset X) (t : X) :
    W.hat (W.partialSum f S) t = if t ∈ S then W.hat f t else 0 := by
  calc
    _ = ∑ s ∈ S, W.hat f s * corr (W.χ s) (W.χ t) := by
      simp only [hat,corr,partialSum,sum_mul,mul_assoc,Law.sum,Law.scale]
    _ = _ := by simp [W.orth]

theorem concentration {f : X → ℝ} (hf : Bounded f) (S : Finset X)
    (ht : ∑ s ∈ Sᶜ, W.hat f s ^ 2 ≤ ζ) :
    let g := W.partialSum f S
    W.supp g ⊆ S ∧ (uniform X).avg (fun x => (f x-g x)^2) ≤ ζ ∧
    l1 (f-g) ≤ √ζ ∧ W.mass g ≤ √S.card := by
  let g := W.partialSum f S
  have e : f-g = W.partialSum f Sᶜ := by
    funext x
    exact sub_eq_of_eq_add ((W.inverse f x).symm.trans
      ((sum_add_sum_compl S _).symm.trans (add_comm _ _)))
  have tail : (uniform X).avg (fun x => (f-g) x ^ 2) ≤ ζ := by
    rw [← W.energy (f-g),e]
    simp only [W.partial_hat,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,
      filter_mem_eq_inter,univ_inter]
    exact ht
  refine ⟨?_,tail,?_,?_⟩
  · intro s h
    simp [supp,W.partial_hat] at h
    exact h.1
  · apply le_sqrt_of_sq_le
    have a := (uniform X).sq_avg (fun x => |(f-g) x|)
    simp only [sq_abs] at a
    exact a.trans tail
  · have a : W.mass g = ∑ i ∈ S, |W.hat f i| := by
      rw [mass,← sum_add_sum_compl S,sum_eq_zero
        (s := Sᶜ) (fun s hs => by simp [g,W.partial_hat,mem_compl.mp hs]),add_zero]
      exact sum_congr rfl fun i hi => by simp [g,W.partial_hat,hi]
    have one := (sum_le_univ_sum_of_nonneg (s := S) (fun i => sq_nonneg (W.hat f i))).trans
      (W.energy_le hf)
    rw [a]
    apply le_sqrt_of_sq_le
    have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |W.hat f i|)
    simpa using cs.trans (mul_le_of_le_one_right (by positivity) (by simpa using one))

end

omit [Nonempty X] [DecidableEq X] in
private theorem count {u : ℝ} (hu : 0 < u) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i ≤ 1)
    (S : Finset X) (hs : ∀ i ∈ S, u ≤ p i) : (S.card:ℝ) ≤ 1/u := by
  rw [le_div_iff₀ hu,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum hs).trans ((sum_le_univ_sum_of_nonneg hp).trans h)

def entropy (p : X → ℝ) := ∑ i, p i * logb 2 (1/p i)

omit [Nonempty X] in
theorem entropy_tail (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i ≤ 1) (hz : 0 < ζ) :
    let L := (2:ℝ)^(entropy p/ζ)
    let S := univ.filter fun i => 1/L ≤ p i
    (S.card:ℝ) ≤ L ∧ ∑ i ∈ Sᶜ, p i ≤ ζ := by
  let L := (2:ℝ)^(entropy p/ζ)
  let S := univ.filter fun i => 1/L ≤ p i
  have hl : 0 < L := by unfold L; positivity
  have nn (i) : 0 ≤ p i * logb 2 (1/p i) := by
    rcases (hp i).eq_or_lt with e|e
    · simp [← e]
    exact mul_nonneg e.le (logb_nonneg (by norm_num) ((one_le_div e).mpr
      ((single_le_sum (fun j _ => hp j) (mem_univ i)).trans h)))
  have top : (∑ i ∈ Sᶜ, p i * logb 2 (1/p i)) ≤ entropy p := sum_le_univ_sum_of_nonneg nn
  have small (i) (hi : i ∈ Sᶜ) (pos : 0 < p i) : entropy p/ζ < logb 2 (1/p i) := by
    have lt : p i < 1/L := by simpa [S] using hi
    exact (lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr
      ((lt_div_iff₀ pos).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hl).mp lt))
  change (S.card:ℝ) ≤ L ∧ ∑ i ∈ Sᶜ, p i ≤ ζ
  refine ⟨by simpa using count (by positivity : 0 < 1/L) hp h S (fun _ a => (mem_filter.mp a).2),?_⟩
  have le (i) (hi : i ∈ Sᶜ) : p i * (entropy p/ζ) ≤ p i * logb 2 (1/p i) := by
    rcases (hp i).eq_or_lt with e|e
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (small i hi e).le e.le
  by_cases a : 0 < entropy p
  · apply le_of_mul_le_mul_right _ (div_pos a hz)
    rw [mul_div_cancel₀ _ hz.ne',sum_mul]
    exact (sum_le_sum le).trans top
  · have z : entropy p = 0 := le_antisymm (le_of_not_gt a) (sum_nonneg fun i _ => nn i)
    have zero (i) (hi : i ∈ Sᶜ) : p i = 0 := by
      apply Classical.byContradiction
      intro he
      have pos := (hp i).lt_of_ne (Ne.symm he)
      have lt := small i hi pos
      rw [z,zero_div] at lt
      exact (not_lt_of_ge (le_of_not_gt a)) ((mul_pos pos lt).trans_le
        ((single_le_sum (fun j _ => nn j) hi).trans top))
    rw [sum_eq_zero zero]
    exact hz.le

omit [Nonempty X] in
theorem moment_tail (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i ≤ 1) (hz : 0 < ζ) (hm : 0 < M)
    (D : Finset X) (high : ∑ i ∈ Dᶜ, p i ≤ ζ/2) (low : ∑ i ∈ D, (p i)^(3/4:ℝ) ≤ M) :
    let S := D.filter fun i => (ζ/(2*M))^4 ≤ p i
    (S.card:ℝ) ≤ (2*M/ζ)^4 ∧ ∑ i ∈ Sᶜ, p i ≤ ζ := by
  let u := ζ/(2*M)
  let S := D.filter fun i => u^4 ≤ p i
  have pu : 0 < u := by unfold u; positivity
  have q := count (by positivity : 0 < u^4) hp h S (fun i hi => (mem_filter.mp hi).2)
  have eq : 1/u^4 = (2*M/ζ)^4 := by rw [← one_pow 4,← div_pow]; simp [u]
  have s : S ⊆ D := filter_subset _ _
  have point (i) (hi : i ∈ D \ S) : p i ≤ (p i)^(3/4:ℝ)*u := by
    have lt : p i < u^4 := by simpa [S,(mem_sdiff.mp hi).1] using (mem_sdiff.mp hi).2
    have a : (p i)^(1/4:ℝ) ≤ u := by
      refine (rpow_le_rpow (hp i) lt.le (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
      rw [← rpow_natCast_mul pu.le]; norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (rpow_nonneg (hp i) _))
    rw [← rpow_add' (hp i) (by norm_num : (3/4:ℝ) + 1/4 ≠ 0)]
    norm_num
  have lost : ∑ i ∈ D \ S, p i ≤ ζ/2 := by
    refine (sum_le_sum point).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i _ _ => rpow_nonneg (hp i) _)).trans low) pu.le).trans_eq ?_
    unfold u
    field_simp
    ring
  refine ⟨q.trans_eq eq,?_⟩
  have part := sum_sdiff (f := p) s
  have allD := sum_add_sum_compl D p
  have allS := sum_add_sum_compl S p
  change ∑ i ∈ Sᶜ, p i ≤ ζ
  linarith

end DNF.Walsh
