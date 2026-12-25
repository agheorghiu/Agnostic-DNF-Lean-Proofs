import DNF.Decision
import DNF.Examples

/-! The elementary weak parity bound used in the introduction. The
distribution in this argument need not be uniform. -/
noncomputable section
open Finset
namespace DNF.Intro
open Restriction Circuit
variable {n s : ℕ}

def union (C : List (Pattern n)) : Pred n := fun x => ∃ T ∈ C, T.holds x

theorem term_advantage (μ : Law (Word n)) (f : Pred n) (T : Pattern n)
    (sub : ∀ x, T.holds x → f x) {c : ℝ}
    (h : ∀ i, |μ.avg (fun x => signed f x * (Walsh.cube n).χ i x)| ≤ c) :
    μ.prob T.holds ≤ c := by
  let W := Walsh.cube n
  let u := bit T.holds
  have h1 (x) : event (T.holds x) = signed f x * u x := by
    by_cases e : T.holds x
    · norm_num [signed,bit,u,e,sub x e]
    · simp [u,bit,e]
  have mass : W.mass u = 1 := Decision.term_mass T
  have eq (x) : event (T.holds x) =
      ∑ i, W.hat u i * (signed f x * W.χ i x) := by
    rw [h1,← W.inverse u x,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [prob_event]
  simp only [eq,Law.sum,Law.scale]
  calc
    _ ≤ ∑ i, |W.hat u i| * c := by
      apply sum_le_sum
      intro i _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = c := by rw [← sum_mul,← Walsh.mass,mass,one_mul]

theorem jackson (μ : Law (Word n)) (C : List (Pattern n)) (hs : C.length ≤ s) :
    ∃ i, 1/(2*(s:ℝ)+1) ≤ |μ.avg (fun x => signed (union C) x * (Walsh.cube n).χ i x)| := by
  classical
  let c := 1/(2*(s:ℝ)+1)
  let f := union C
  by_contra! h
  have p (j : Fin C.length) : μ.prob (C.get j).holds ≤ c :=
    term_advantage μ f _ (fun _ ht => ⟨_,List.get_mem C j,ht⟩) (fun i => (h i).le)
  have a : μ.prob f ≤ s*c := by
    refine le_trans ?_ ((μ.union_bound fun j => (C.get j).holds).trans ?_)
    · apply μ.prob_mono
      rintro x ⟨T,ht,hx⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨j,hx⟩
    · have b := sum_le_card_nsmul univ (fun j => μ.prob (C.get j).holds) c (fun j _ => p j)
      simp only [card_univ,Fintype.card_fin,nsmul_eq_mul] at b
      exact b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by unfold c; positivity))
  have dc := h (Walsh.cube n).dc
  simp only [Walsh.one,mul_one,signed,bit,Law.sub,Law.scale,Law.const,← prob_event] at dc
  have b : 1-c < 2*μ.prob f := by
    change |2*μ.prob f-1| < c at dc
    linarith [(abs_lt.mp dc).1]
  have e : (2*(s:ℝ)+1)*c = 1 := mul_div_cancel₀ _ (by positivity)
  linarith

theorem width_elimination (μ : Law (Word n)) (C : List (Pattern n)) (w N : ℕ)
    (hw : ∀ T ∈ C, 0 < T.vars.card ∧ T.vars.card ≤ w) {τ : ℝ} (ht : 0 ≤ τ) :
    let B := ∑ i : Fin w, n.choose (i.val+1)*2^(i.val+1)
    (μ.iid N).prob (fun z => B*τ < μ.prob
      (fun x => ¬(union C x ↔ predict (condition (w := w)) (union C) z x))) ≤
      B*Real.exp (-(N:ℝ)*τ) := by
  have real : ∀ x, union C x → ∃ i : Terms n w, condition i x ∧ ∀ y, condition i y → union C y := by
    rintro x ⟨T,ht,hx⟩
    obtain ⟨i,hi⟩ := enumerate T (hw _ ht).1 (hw _ ht).2
    exact ⟨i,hi.symm ▸ hx,fun y hy => ⟨T,ht,hi ▸ hy⟩⟩
  simpa only [terms] using (elimination condition (union C) μ N ht real).2

end DNF.Intro
