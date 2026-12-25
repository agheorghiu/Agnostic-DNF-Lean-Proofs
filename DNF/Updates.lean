import DNF.Validation
import DNF.Search

/-! A reusable line procedure. The candidate generator sees only values
of the residual at its preselected points. A fresh sample scores the
candidates and the most correlated one is used for the clipped update. -/
noncomputable section
open Finset Real
namespace DNF

theorem Law.iid_coord {X : Type} (μ : Law X) {n : ℕ} (i : Fin n) (f : X → ℝ) :
    (μ.iid n).avg (fun v => f (v i)) = μ.avg f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [Law.iid,Law.const]
    | succ j => simp [Law.iid,ih,Law.const]

namespace Update
variable {X S P I : Type} [Fintype X] [Nonempty X] {γ : ℝ}

def residual (h : X → ℝ) (v : Score X) := fun x => (h x-v.val x)/2
def dist (h : X → ℝ) (v : Score X) := (uniform X).avg fun x => (h x - v.val x)^2

omit [Fintype X] [Nonempty X] in
theorem bounded {h : X → ℝ} (hh : Bounded h) (v : Score X) : Bounded (residual h v) := by
  intro x
  dsimp only [residual]
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_one (by norm_num)]
  exact diff_le_two hh v.property x

def move (v q : Score X) (γ σ : ℝ) : Score X :=
  ⟨fun x => clip (v.val x + γ*σ*q.val x), fun _ => clip_bound _⟩

theorem closer {a : ℝ} (h : |a| ≤ 1) (b : ℝ) : (a-clip b)^2 ≤ (a-b)^2 := by
  linarith [projected b a h,sq_nonneg (b-clip b)]

theorem descent {h : X → ℝ} (hh : Bounded h) (v q : Score X) {σ : ℝ}
    (hσ : |σ| = 1) (hg : 0 ≤ γ)
    (gain : γ/2 ≤ σ*corr (residual h v) q.val) :
    dist h (move v q γ σ) ≤ dist h v - γ^2 := by
  calc
    _ ≤ dist h v - 4*γ*σ*corr (residual h v) q.val + γ^2 := by
      unfold dist corr
      conv_rhs => rhs; rw [← (uniform X).const (γ^2)]
      rw [← Law.scale, ← Law.sub, ← Law.add]
      apply Law.mono
      intro x
      refine (closer (hh x) (v.val x + γ*σ*q.val x)).trans ?_
      have h1 : |σ*q.val x| ≤ 1 := by rw [abs_mul,hσ,one_mul]; exact q.property x
      have h2 : (σ*q.val x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
      dsimp only [residual]
      linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg γ)]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left gain hg]

variable [Fintype I] [Nonempty I] [Numbered I]

def chooseIndex (e : I → ℝ) := best (fun i => -|e i|)

def estimate {N : ℕ} (cs : I → Score X) (z : Fin N → X) (data : Fin N → ℝ) (i : I) :=
  (∑ j, data j * (cs i).val (z j))/(N:ℝ)

def step (γ : ℝ) (v : Score X) (cs : I → Score X) (e : I → ℝ) :=
  let i := chooseIndex e
  if |e i| < 3*γ/4 then none else some (move v (cs i) γ (sgn (e i)))

def scores (f : X → ℝ) (cs : I → Score X) {N : ℕ} (z : Fin N → X) :=
  estimate cs z (f ∘ z)

omit [Nonempty I] [Numbered I] in
theorem score_accurate {f : X → ℝ} (hf : Bounded f) (cs : I → Score X)
    (N : ℕ) [NeZero N] (hg : 0 ≤ γ) :
    ((uniform X).iid N).prob (fun z => ∃ i, γ/4 < |scores f cs z i - corr f (cs i).val|) ≤
      2*Fintype.card I*exp (-2*N*(γ/8)^2) := by
  let g := fun i x => (1+f x*(cs i).val x)/2
  have h (i : I) : Law.UnitRange (g i) := by
    intro x
    have h0 : |f x * (cs i).val x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf x)).trans ((cs i).property _)
    unfold g
    have := abs_le.mp h0
    constructor <;> linarith
  refine le_trans ?_ ((uniform X).validation g h N (by positivity : 0 ≤ γ/8))
  apply Law.prob_mono
  rintro z ⟨i,hi⟩
  refine ⟨i,?_⟩
  have e : Law.sampleAvg (g i) z - (uniform X).avg (g i) =
      (scores f cs z i - corr f (cs i).val)/2 := by
    have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [Law.sampleAvg,g,Law.div,Law.add,Law.const,corr,scores,estimate,Function.comp_apply]
    rw [show ∀ a : Fin N → ℝ, (∑ i, a i/2) = (∑ i, a i)/2 by
          intro a; simp only [div_eq_mul_inv, sum_mul],
        sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

def Good (goal : Score X → Prop) (h : X → ℝ) (γ : ℝ) (v : Score X) : Option (Score X) → Prop
  | none => goal v
  | some u => dist h u ≤ dist h v - γ^2

theorem step_good {h : X → ℝ} (hh : Bounded h) (v : Score X) (goal : Score X → Prop)
    (cs : I → Score X) (e : I → ℝ) (hg : 0 ≤ γ)
    (found : ¬ goal v → ∃ i, γ ≤ |corr (residual h v) (cs i).val|)
    (accurate : ∀ i, |e i - corr (residual h v) (cs i).val| ≤ γ/4) :
    Good goal h γ v (step γ v cs e) := by
  let i := chooseIndex e
  unfold step
  dsimp only
  split
  · rename_i k
    change goal v
    by_contra hbad
    obtain ⟨j,hj⟩ := found hbad
    have le : -|e i| ≤ -|e j| := best_le (fun i => -|e i|) j
    have hk := abs_sub_le (corr (residual h v) (cs j).val) (e j) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at hk
    change |e i| < _ at k
    linarith [accurate j]
  · rename_i k
    apply descent hh _ _ _ hg
    · have ha := abs_le.mp (accurate i)
      change ¬ |e i| < _ at k
      change _ ≤ sgn (e i) * corr _ (cs i).val
      unfold sgn
      split
      · rename_i he
        rw [abs_of_nonneg he] at k
        linarith
      · rename_i he
        rw [abs_of_neg (not_le.mp he)] at k
        linarith
    · unfold sgn; split <;> norm_num

end Update
end DNF
