import DNF.Potential
import Mathlib.Analysis.Convex.Deriv

/-! Connect the tangent formulation of the grid lemma to differentiable
convex functions on the real line. -/
noncomputable section
namespace DNF

def Potential.ofConvex (f : ℝ → ℝ) (h : ConvexOn ℝ Set.univ f)
    (d : Differentiable ℝ f) (b : Bounded (deriv f)) : Potential where
  value := f
  slope := deriv f
  mono _ _ le := h.monotoneOn_deriv (fun x _ => d x) (Set.mem_univ _) (Set.mem_univ _) le
  bound := b
  tangent x y := by
    rcases lt_trichotomy x y with lt|rfl|lt
    · have e := h.deriv_le_slope (Set.mem_univ _) (Set.mem_univ _) lt (d x)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr lt)] at e
      linarith
    · simp
    · have e := h.slope_le_deriv (Set.mem_univ _) (Set.mem_univ _) lt (d x)
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr lt)] at e
      linarith

namespace Quadratic
variable {L : ℝ}

theorem piecewise (hl : 0 < L) (x : ℝ) :
    phi L x = if |x| ≤ L then x^2/(2*L) else |x|-L/2 := by
  unfold phi q clip
  split
  · rename_i h
    obtain ⟨lo,hi⟩ := abs_le.mp h
    rw [min_eq_left ((div_le_iff₀ hl).mpr (by linarith)),
      max_eq_right ((le_div_iff₀ hl).mpr (by linarith))]
    field_simp; ring
  · rename_i h
    rw [abs_le] at h
    by_cases le : x ≤ L
    · have lo := lt_of_not_ge (fun p => h ⟨p,le⟩)
      rw [min_eq_left ((div_le_iff₀ hl).mpr (by linarith)),
        max_eq_left ((div_le_iff₀ hl).mpr (by linarith)),
        abs_of_neg (by linarith)]
      ring
    · rw [min_eq_right ((le_div_iff₀ hl).mpr (by linarith)),
        max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_pos (by linarith)]
      ring

theorem smooth (hl : 0 < L) (v h : ℝ) :
    phi L (v+h) ≤ phi L v + q L v * h + h^2/(2*L) := by
  have key (z : ℝ) : h*z-L*z^2/2 ≤ h^2/(2*L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (h-L*z)]
  have e := optimal hl v (q L (v+h)) (clip_bound _)
  have k := key (q L (v+h)-q L v)
  unfold phi at *
  linarith

theorem slope_bound (hl : 0 < L) (x y : ℝ) : |q L x-q L y| ≤ |x-y|/L := by
  have h := projected (x/L) (q L y) (clip_bound _)
  have k := projected (y/L) (q L x) (clip_bound _)
  change (x/L-q L x)*(q L y-q L x) ≤ 0 at h
  change (y/L-q L y)*(q L x-q L y) ≤ 0 at k
  have le : (q L x-q L y)^2 ≤ (x/L-y/L)^2 := by
    linarith [sq_nonneg (x/L-y/L-(q L x-q L y))]
  rw [← sub_div,← sq_abs ((x-y)/L),abs_div,abs_of_pos hl,← sq_abs] at le
  exact le_of_sq_le_sq le (by positivity)

open Filter Topology in
theorem derivative (hl : 0 < L) (x : ℝ) : HasDerivAt (phi L) (q L x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < c*(2*L) by positivity)] with h hh
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh
  have lo := (potential hl).tangent x (x+h)
  change phi L x - phi L (x+h) ≤ (x-(x+h))*q L x at lo
  simp only [smul_eq_mul,Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ phi L (x+h)-phi L x-h*q L x by linarith)]
  refine le_trans (b := h^2/(2*L)) (by linarith [smooth hl x h]) ?_
  rw [div_le_iff₀ (by positivity),← sq_abs,sq,mul_right_comm c]
  exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)

theorem convex (hl : 0 < L) : ConvexOn ℝ Set.univ (phi L) := by
  apply Monotone.convexOn_univ_of_deriv (fun x => (derivative hl x).differentiableAt)
  rw [show deriv (phi L) = q L from funext fun x => (derivative hl x).deriv]
  exact (potential hl).mono

end Quadratic
end DNF
