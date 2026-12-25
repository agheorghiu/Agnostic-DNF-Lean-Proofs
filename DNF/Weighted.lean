import DNF.Norm

/-! Weighted Fourier sum on a random line. All bounds refer to a single
joint restriction of the circuit. No independence between its gates is used. -/
noncomputable section
open Finset
namespace DNF.Spectrum
open Restriction Switch Circuit

variable {n m t d : ℕ} {p q : Rate} {f : Pred n}

theorem full_branch : Branch (size (n := n)) 5 := by
  intro f r i hi
  have h := branch Rate.all f r i hi
  simp only [after_all] at h
  norm_num [Rate.all] at h
  exact h

theorem fixed_cost (f : Pred n) {r : Mask n} (h : Fixed (Circuit.bit f) r) :
    size (f ∘ complete r) ≤ 1 := by
  let x : Word n := fun _ => false
  have e : Circuit.bit (f ∘ complete r) = fun _ => event (f (complete r x)) :=
    funext fun y => h y x
  rw [size,e,const,abs_of_nonneg (event_nonneg _)]
  exact event_le _

theorem last (ht : 1 ≤ t) (small : 512*p.val*t ≤ 1) (h : Simple t f) :
    after size p f ≤ 60 := by
  obtain ⟨b,F,width,hF⟩ := h
  let C : Family n 1 := fun _ => F
  refine le_trans ?_ (final_cost ht small width)
  apply Law.mono
  intro r
  have htree : Tree (Fixed (cnf F)) r (1 + depth C 1 r) :=
    (depth_spec C 1 r).bind fun _ h => h 0
  have eq : (fun x => event (f x ↔ b = true)) = cnf F := by
    funext x; rw [Description.cnf_event,← hF]
  have imp (s : Mask n) (k : Fixed (cnf F) s) : Fixed (Circuit.bit f) s := by
    rw [← eq] at k
    intro x y
    have hv := k x y
    cases b <;> by_cases hx : f (complete s x) <;> by_cases hy : f (complete s y) <;>
      simp [hx,hy,bit] at hv ⊢
  have hv := charge full_branch (by norm_num) (by norm_num : (0:ℝ) ≤ 1)
    (htree.map imp) (fun _ h => fixed_cost f h)
  rw [mul_one,add_comm] at hv
  exact hv

private theorem future (hm : 1 ≤ m) (ht : 1 ≤ t) (hp : 512*p.val*t ≤ 1)
    (hq : 512*q.val*residualDepth m ≤ 1) {B : ℝ} (hb : 0 ≤ B)
    (leaf : ∀ g : Pred n, Layered m (residualDepth m) d g → after size (q.power (d+1)) g ≤ B)
    (h : Layered m t (d+1) f) :
    after size (p.times (q.power (d+1))) f ≤ 2*B := by
  have h0 := (q.power (d+1)).lo
  have k : (q.power (d+1)).val ≤ q.val := pow_le_of_le_one q.lo q.hi (by omega)
  have h1 : 512*(q.power (d+1)).val*residualDepth m ≤ 1 := by
    refine le_trans ?_ hq
    gcongr
  exact remove_layer (branch _) (by linarith) hb leaf
    (fun _ width => path_cost hm ht hp width h0 h1) h

theorem subsequent (hm : 1 ≤ m) (hq : 512*q.val*residualDepth m ≤ 1)
    (h : Layered m (residualDepth m) d f) :
    after size (q.power (d+1)) f ≤ 60*2^d := by
  induction d generalizing f with
  | zero =>
    have e : q.power (0+1) = q := by cases q; simp [Rate.power]
    rw [e,pow_zero,mul_one]
    exact last (log_pos hm) hq (bottom h)
  | succ d ih =>
    rw [Rate.power_succ q (d+1),pow_succ',mul_left_comm]
    exact future hm (log_pos hm) hq hq (by positivity) (fun _ hg => ih hg) h

/-- The weighted Fourier lemma, with `d=h-2` and bottom width one
when used after adding the dummy layer. -/
theorem weighted (hm : 1 ≤ m) (ht : 1 ≤ t) (hp : 512*p.val*t ≤ 1)
    (hq : 512*q.val*residualDepth m ≤ 1) (h : Layered m t (d+1) f) :
    ((p.times (q.power (d+1))).coin n).avg
      (fun r => norm (Circuit.bit f ∘ complete r)) ≤ 60*2^(d+1) := by
  rw [pow_succ',mul_left_comm]
  exact future hm ht hp hq (by positivity) (fun _ hg => subsequent hm hq hg) h

theorem truncate (t : ℕ) (f : Word n → ℝ) :
    ∃ r : Rep (Parity.short t) f, r.weight ≤ norm f ∧ l1 r.err ≤ norm f / 4^t := by
  let S := univ.filter fun s : Word n => (Bucket.support s).card ≤ t
  let e := (Fintype.equivFin S).symm
  let W := Walsh.cube n
  let err := fun x => ∑ s ∈ Sᶜ, W.hat f s * W.χ s x
  have eq (g : Word n → ℝ) : ∑ i, g (e i).val = ∑ s ∈ S, g s := by
    rw [sum_subtype S (fun i => Iff.rfl)]
    exact e.sum_comp (fun s => g s.val)
  have h (x) : f x = (∑ i, W.hat f (e i).val * W.χ (e i).val x) + err x := by
    rw [eq (fun s => W.hat f s * W.χ s x),← W.inverse f x]
    exact (sum_add_sum_compl S (fun s => W.hat f s * W.χ s x)).symm
  refine ⟨⟨_,fun i => W.hat f (e i).val,fun i => W.χ (e i).val,
    fun i => ⟨_,(mem_filter.mp (e i).property).2,rfl⟩,err,h⟩,?_,?_⟩
  · change (∑ i, |W.hat f (e i).val|) ≤ _
    rw [eq (fun s => |W.hat f s|)]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (f := fun s => weight s * |W.hat f s|) (fun s _ _ =>
        mul_nonneg (by unfold weight; positivity) (abs_nonneg _)))
    exact sum_le_sum fun s _ => le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
  · apply Law.le
    intro x
    change |err x| ≤ _
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity :
      (0:ℝ) ≤ 4^t)).trans ?_
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ Sᶜ)
      (f := fun s => weight s * |W.hat f s|) (fun s _ _ =>
        mul_nonneg (by unfold weight; positivity) (abs_nonneg _)))
    apply sum_le_sum
    intro s hs
    have hdeg : t < (Bucket.support s).card := by simpa [S] using hs
    rw [abs_mul,W.unit,mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdeg.le) (abs_nonneg _)

end DNF.Spectrum
