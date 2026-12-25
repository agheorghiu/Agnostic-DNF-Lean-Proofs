import DNF.Concentration
import DNF.Potential
import DNF.Numbering

/-! Validation, the realizable margin argument, and amplification of the
agnostic guarantee. Candidates share a single independent validation set. -/
noncomputable section
open Finset Real
namespace DNF

variable {X : Type} [Fintype X] [Nonempty X]

def examples (y : Score X) : Law (X × Bool) :=
  (uniform X).bind fun x =>
    (Law.weighted _ (labelWeight_pos y x) (labelWeight_sum y x)).map (Prod.mk x)

def loss (h : Hyp X) (z : X × Bool) := (1-signOf z.2 * h.val z.1)/2

omit [Fintype X] [Nonempty X] in
theorem binary_loss (h : Hyp X) : Law.Binary (loss h) := by
  rintro ⟨x,b⟩
  rcases h.property x with k|k <;> cases b <;> norm_num [loss, signOf, k]

theorem risk_identity (h : Hyp X) (y : Score X) :
    (examples y).avg (loss h) = risk y.val h.val := by
  rw [examples, Law.avg_bind, risk, corr]
  conv_rhs => lhs; lhs; rw [← (uniform X).const 1]
  rw [← Law.sub, ← Law.div]
  apply Law.congr
  intro x
  simp [Law.weighted, Law.map, Fintype.sum_bool, loss, signOf, labelWeight, fraction]
  ring

variable {J N : ℕ} [NeZero J] [NeZero N]

def wins {I : Type} [Numbered I] (v : I → ℝ) (i : I) :=
  ∀ j, v i ≤ v j ∧ (v i = v j → Numbered.code i ≤ Numbered.code j)

theorem winner {I : Type} [Fintype I] [Numbered I] [Nonempty I] (v : I → ℝ) : ∃ i, wins v i := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ v univ_nonempty
  let S := univ.filter (fun i => v i = v a)
  obtain ⟨b,hb,h⟩ := exists_min_image S Numbered.code ⟨a,by simp [S]⟩
  have e := (mem_filter.mp hb).2
  exact ⟨b,fun i => ⟨e.le.trans (ha i (mem_univ _)),
    fun h' => h i (mem_filter.mpr ⟨mem_univ _,h'.symm.trans e⟩)⟩⟩

/-- A split between equal scores is decided by the same order for all inputs. -/
def best {I : Type} [Fintype I] [Numbered I] [Nonempty I] (v : I → ℝ) := (winner v).choose

theorem best_iff {I : Type} [Fintype I] [Numbered I] [Nonempty I] (v : I → ℝ) (i : I) :
    best v = i ↔ wins v i := by
  have h : wins v (best v) := (winner v).choose_spec
  refine ⟨fun e => e ▸ h,fun w => ?_⟩
  have eq := le_antisymm (h i).1 (w _).1
  exact Numbered.code.injective (le_antisymm ((h i).2 eq) ((w _).2 eq.symm))

theorem best_le {I : Type} [Fintype I] [Numbered I] [Nonempty I] (v : I → ℝ) (i : I) :
    v (best v) ≤ v i :=
  ((winner v).choose_spec i).1

def select {I : Type} [Fintype I] [Numbered I] [Nonempty I] (v : I → Hyp X) (z : Fin N → X × Bool) :=
  v (best (fun i => Law.sampleAvg (loss (v i)) z))

theorem select_bound {I : Type} [Fintype I] [Numbered I] [Nonempty I] (v : I → Hyp X) (y : Score X)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (N : ℕ) [NeZero N] (j : I) :
    ((examples y).iid N).prob (fun z => risk y.val (v j).val + 2*ξ <
      risk y.val (select v z).val) ≤ 2*Fintype.card I*exp (-2*N*ξ^2) := by
  refine le_trans ?_ ((examples y).validation (fun i => loss (v i))
    (fun i x => by rcases binary_loss (v i) x with h|h <;> simp [h]) N hξ)
  apply Law.prob_mono
  intro z hz
  by_contra! bad
  simp only [risk_identity] at bad
  let a := fun i => Law.sampleAvg (loss (v i)) z
  change risk y.val (v j).val + 2*ξ < risk y.val (v (best a)).val at hz
  linarith [(abs_le.mp (bad j)).2, (abs_le.mp (bad (best a))).1, best_le a j]

def validate (μ : Law (Hyp X)) (y : Score X) (J N : ℕ) [NeZero J] : Law (Hyp X) :=
  (μ.iid J).bind fun v => ((examples y).iid N).map (select v)

theorem amplify (μ : Law (Hyp X)) (y : Score X) (J N : ℕ) [NeZero J] [NeZero N]
    {ξ r q : ℝ} (hξ : 0 ≤ ξ) (fail : μ.prob (fun h => r < risk y.val h.val) ≤ q) :
    (validate μ y J N).prob (fun h => r+2*ξ < risk y.val h.val) ≤
      q^J + 2*J*exp (-2*N*ξ^2) := by
  let bad := fun h : Hyp X => r < risk y.val h.val
  let A := fun v : Fin J → Hyp X => ∀ i, bad (v i)
  have hp : (μ.iid J).prob A ≤ q^J :=
    (μ.all_iid bad J).le.trans (pow_le_pow_left₀ (μ.prob_nonneg _) fail J)
  rw [add_comm (q^J)]
  refine le_trans ?_ (add_le_add le_rfl hp)
  rw [validate, Law.prob, Law.avg_bind, Law.prob]
  conv_rhs => lhs; rw [← (μ.iid J).const (2*J*exp (-2*N*ξ^2))]
  rw [← Law.add]
  apply Law.mono
  intro v
  change ((examples y).iid N).prob (fun z => r+2*ξ < risk y.val (select v z).val) ≤ _
  split
  · exact (Law.prob_le_one _ _).trans (le_add_of_nonneg_left (by positivity))
  · rename_i h
    change ¬∀ i, r < risk y.val (v i).val at h
    push_neg at h
    obtain ⟨j,hj⟩ := h
    rw [add_zero]
    have b := select_bound v y hξ N j
    rw [Fintype.card_fin] at b
    exact le_trans (Law.prob_mono _ fun z hz => by linarith) b

def classify (v : Score X) : Hyp X := ⟨_, sign_sgn v.val⟩

theorem margin_identity (Y : Hyp X) (P : X → ℝ)
    (margin : ∀ x, 1 ≤ Y.val x * P x) (v : Score X) :
    risk Y.val (classify v).val ≤ corr P (Y.val-v.val) := by
  unfold risk corr
  conv_lhs => lhs; lhs; rw [← (uniform X).const 1]
  rw [← Law.sub, ← Law.div]
  apply Law.mono
  intro x
  have h := margin x
  have hv := abs_le.mp (v.property x)
  simp only [classify, Pi.sub_apply, sgn]
  rcases Y.property x with e|e <;> rw [e] at h ⊢ <;> split <;> nlinarith

theorem margin_expected (Y : Hyp X) (P : X → ℝ)
    (margin : ∀ x, 1 ≤ Y.val x * P x) (μ : Law (Score X)) {ε : ℝ}
    (grid : μ.avg (fun v => |corr P (Y.val-v.val)|) ≤ ε/16) :
    (μ.map classify).avg (fun h => risk Y.val h.val) ≤ ε/16 :=
  le_trans (μ.mono fun v => (margin_identity Y P margin v).trans (le_abs_self _)) grid

/-- Corollary 5.1. The explicit bounds on the trial and validation sizes
are written as inequalities to avoid rounding conventions. -/
theorem margin (Y : Hyp X) (P : X → ℝ)
    (hm : ∀ x, 1 ≤ Y.val x * P x) (μ : Law (Score X)) {ε δ : ℝ} (he : 0 < ε)
    (grid : μ.avg (fun v => |corr P (Y.val-v.val)|) ≤ ε/16)
    (trials : (1/4:ℝ)^J ≤ δ/2) (sample : 2*J*exp (-2*N*(ε/4)^2) ≤ δ/2) :
    (validate (μ.map classify) ⟨Y.val,Y.property.bounded⟩ J N).prob
      (fun h => ε < risk Y.val h.val) ≤ δ := by
  let ν := μ.map classify
  have mark := ν.markov (f := fun h => risk Y.val h.val)
    (fun h => (risk_bounds Y.property.bounded h.property.bounded).1) (ε/4)
  have h : ν.prob (fun h => ε/4 < risk Y.val h.val) ≤ 1/4 := by
    refine le_trans (ν.prob_mono fun _ hh => le_of_lt hh) ?_
    apply le_of_mul_le_mul_left _ (by linarith : 0 < ε/4)
    exact mark.trans ((margin_expected Y P hm μ grid).trans (by linarith))
  have b := amplify ν ⟨Y.val,Y.property.bounded⟩ J N (by positivity : 0 ≤ ε/4) h
  refine le_trans ?_ (b.trans (by linarith))
  exact Law.prob_mono _ fun z hz => by dsimp at *; linarith

theorem agnostic_validation (C : Hyp X) (y : Score X) (μ : Law (Hyp X))
    {α δ : ℝ} (ha : 0 < α) (hu : α ≤ 1/2)
    (hr : μ.avg (fun h => risk y.val h.val) ≤ risk y.val C.val + α/4)
    (trials : (1-α/5)^J ≤ δ/2) (sample : 2*J*exp (-2*N*(α/4)^2) ≤ δ/2) :
    (validate μ y J N).prob (fun h => risk y.val C.val + α < risk y.val h.val) ≤ δ := by
  let r := risk y.val C.val
  obtain ⟨h0,h1⟩ := risk_bounds y.property C.property.bounded
  have mark := μ.markov (f := fun h => risk y.val h.val)
    (fun h => (risk_bounds y.property h.property.bounded).1) (r + α/2)
  have h : μ.prob (fun h => r + α/2 < risk y.val h.val) ≤ 1-α/5 := by
    refine le_trans (μ.prob_mono fun _ hh => le_of_lt hh) ?_
    apply le_of_mul_le_mul_left _ (show 0 < r + α/2 by unfold r; positivity)
    refine mark.trans (hr.trans ?_)
    unfold r
    nlinarith
  have b := amplify μ y J N (by positivity : 0 ≤ α/4) h
  rw [show r + α/2 + 2*(α/4) = risk y.val C.val + α by unfold r; ring] at b
  exact b.trans (by linarith)

end DNF
