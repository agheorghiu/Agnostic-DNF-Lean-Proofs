import DNF.Fresh

/-! Flatten the training and validation replies into one binary vector.
Every entry is a fresh draw conditional on the corresponding address. -/
noncomputable section
open Finset Classical
namespace DNF
variable {X Y I : Type} {n J K N q : ℕ}

theorem Law.sequence_prod (k : X → Law Y) (t : Fin J → X) (f : Fin J → Y → ℝ) :
    (Law.sequence k t).avg (fun s => ∏ i, f i (s i)) =
      ∏ i, (k (t i)).avg (f i) := by
  induction J with
  | zero => simp [Law.sequence]
  | succ J ih =>
    simp only [Law.sequence,Law.avg_bind,Law.avg_map,Fin.prod_univ_succ,Fin.cons_zero,
      Fin.cons_succ,Law.scale,ih (Fin.tail t) (fun i => f i.succ),Law.mul]
    rfl

theorem Law.product_ext [Fintype I] {μ ν : Law (I → Bool)}
    (h : ∀ f : I → Bool → ℝ, μ.avg (fun s => ∏ i, f i (s i)) =
      ν.avg (fun s => ∏ i, f i (s i))) : μ = ν := by
  apply same; intro v
  have d (s t : I → Bool) :
      (∏ i, event (s i = t i)) = event (s = t) := by
    by_cases he : s = t
    · simp [he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [event_false he,prod_eq_zero (mem_univ i) (event_false hi)]
  have e (s : I → Bool) : v s = ∑ t, v t * ∏ i, event (s i = t i) := by
    simp_rw [d]
    simp [event]
  rw [show v = _ from funext e]
  rw [Law.sum,Law.sum]
  apply sum_congr rfl; intro t _
  rw [Law.scale,Law.scale,h (fun i b => event (b = t i))]

namespace Oracle
open Restriction

def oracle (y : Score (Word n)) (addr : Fin q → Word n) : Law (Word q) :=
  Law.products (fun i => labelWeight y (addr i))
    (fun i => labelWeight_pos y (addr i)) (fun i => labelWeight_sum y (addr i))

variable [Fintype I] (a : X → I → Word n)

theorem column (y : Score (Word n)) (x : X) (f : I → Bool → ℝ) :
    (labels (pull (a x) y)).avg
      (fun v => ∏ i, f i (decide (v.val i = 1))) =
      ∏ i, ∑ b, labelWeight y (a x i) b * f i b := by
  have e (b : Bool) : decide (signOf b = 1) = b := by cases b <;> norm_num [signOf]
  simp only [labels,Law.avg_map,e]
  exact Law.products_avg _ _ _ f

theorem product (t : Fin J → X) (u : Fin N → Word n) (y : Score (Word n))
    (f : Positions I J K N → Bool → ℝ) :
    (observe a y K t u).avg (fun s => ∏ i, f i (answersAt s i)) =
    ∏ i, ∑ b, labelWeight y (site a t u i) b * f i b := by
  simp only [Positions,observe,Law.avg_bind,Law.avg_map,Fintype.prod_sum_type,
    Fintype.prod_prod_type,site,answersAt,Sum.elim_inl,Sum.elim_inr,Law.scale,Law.mul]
  let F (j : Fin J) (v : Fin K → Hyp I) :=
    ∏ k, ∏ i, f (.inl (j,k,i)) (decide ((v k).val i = 1))
  let G (i : Fin N) (b : Bool) := f (.inr i) b
  let v := fun x => Law.weighted _ (labelWeight_pos y x) (labelWeight_sum y x)
  change (Law.sequence (fresh a y K) t).avg (fun x => (Law.sequence v u).avg fun z =>
    (∏ j, F j (x j)) * ∏ i, G i (z i)) = _
  simp_rw [fun x : Fin J → Fin K → Hyp I => (Law.sequence v u).scale
    (∏ j, F j (x j)) (fun z => ∏ i, G i (z i))]
  rw [Law.mul,Law.sequence_prod _ t F,Law.sequence_prod v u G]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) rfl
  intro j _
  rw [fresh,Law.independent _ (fun k (v : Hyp I) => ∏ i, f (.inl (j,k,i)) (decide (v.val i = 1)))]
  exact prod_congr rfl fun k _ => column a y (t j) (fun i => f (.inl (j,k,i)))

theorem transcript (t : Fin J → X) (u : Fin N → Word n) (y : Score (Word n))
    (e : Fin q ≃ Positions I J K N) :
    (observe a y K t u).map (fun v => answersAt v ∘ e) = oracle y (site a t u ∘ e) := by
  apply Law.product_ext
  intro f
  rw [Law.avg_map,oracle,Law.products_avg]
  have h := product a t u y (fun i => f (e.symm i))
  simp_rw [← e.prod_comp] at h
  simpa only [Equiv.symm_apply_apply,Function.comp_apply] using h

end Oracle
end DNF
