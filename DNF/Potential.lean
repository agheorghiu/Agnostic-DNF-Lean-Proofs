import DNF.Cartesian
import DNF.Sampling

/-! Section 5.2. The tangent and smoothness inequalities follow from the
optimality inequality for projection onto the interval. We store `Vᵢ/i`,
so the boundedness invariant is part of the state type. -/
noncomputable section
open Finset
namespace DNF

theorem projected (v z : ℝ) (hz : |z| ≤ 1) :
    (v-clip v)*(z-clip v) ≤ 0 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hz
  unfold clip
  rcases le_total v (-1) with h|h
  · rw [max_eq_left ((min_le_left _ _).trans h)]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rcases le_total v 1 with k|k
  · rw [min_eq_left k, max_eq_right h]; simp
  · rw [min_eq_right k, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

namespace Quadratic
variable {L : ℝ}
def q (L v : ℝ) := clip (v/L)
def phi (L v : ℝ) := v * q L v - L * q L v ^ 2 / 2

theorem optimal (hl : 0 < L) (v z : ℝ) (hz : |z| ≤ 1) :
    v*z - L*z^2/2 + L*(z - q L v)^2/2 ≤ phi L v := by
  have h := mul_nonpos_of_nonneg_of_nonpos hl.le (projected (v/L) z hz)
  rw [← mul_assoc, mul_sub L, mul_div_cancel₀ _ hl.ne'] at h
  unfold phi q
  linarith

def potential (hl : 0 < L) : Potential where
  value := phi L
  slope := q L
  tangent x y := by
    have h := optimal hl y (q L x) (clip_bound _)
    unfold phi at *
    linarith [mul_nonneg hl.le (sq_nonneg (q L x - q L y))]
  mono _ _ h := max_le_max le_rfl (min_le_min (div_le_div_of_nonneg_right h hl.le) le_rfl)
  bound _ := clip_bound _

theorem lower (hl : 0 < L) (v c : ℝ) (hc : |c| ≤ 1) : c*v - L/2 ≤ phi L v := by
  have h : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  linarith [optimal hl v c hc, mul_nonneg hl.le (sq_nonneg (c-q L v)),
    mul_le_mul_of_nonneg_left h hl.le]

theorem upper (hl : 0 < L) (v h : ℝ) (hh : |h| ≤ 1) :
    phi L (v+h) ≤ phi L v + q L v * h + 1/(2*L) := by
  have hz : h^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have key (z : ℝ) : h*z-L*z^2/2 ≤ 1/(2*L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (h-L*z)]
  have h' := optimal hl v (q L (v+h)) (clip_bound _)
  have h'' := key (q L (v+h)-q L v)
  unfold phi at *
  linarith

variable {X : Type}

def zero : Score X := ⟨fun _ => 0, by intro x; simp⟩

def input (i : ℕ) (u f : Score X) : Score X :=
  ⟨fun x => (i * u.val x + f.val x)/(i+1:ℝ), by
    intro x
    dsimp
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < i+1), div_le_one (by positivity)]
    refine (abs_add_le _ _).trans (add_le_add ?_ (f.property x))
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (u.property x)⟩

theorem input_eq (i : ℕ) (u f : Score X) (x : X) :
    ((i:ℝ)+1) * (input i u f).val x = i*u.val x + f.val x :=
  mul_div_cancel₀ _ (by positivity)

def predict (L : ℝ) (i : ℕ) (u : Score X) : Score X :=
  ⟨fun x => q L (i*u.val x), fun _ => clip_bound _⟩

abbrev Procedure (X : Type) := ℕ → Law (Score X → Score X)

def states (H : Procedure X) (f : Score X) : ℕ → Law (Score X)
  | 0 => Law.point zero
  | i+1 => (states H f i).bind fun u => (H i).map fun F => F (input i u f)

def trial [Fintype X] (H : Procedure X) (L : ℕ) [NeZero L] (f : Score X) : Law (Hyp X) :=
  (uniform (Fin (L^2))).bind fun i =>
    (states H f i).bind fun u => roundSign (predict L i u)

variable [Fintype X] [Nonempty X] {C : Hyp X} {H : Procedure X} {ρ : ℝ}

structure Accurate (H : Procedure X) (C : Hyp X) (hl : 0 < L) (ρ : ℝ) (T : ℕ) : Prop where
  corr : ∀ i < T, ∀ g : Score X,
    (H i).avg (fun F => |DNF.corr C.val (g.val - (F g).val)|) ≤ ρ
  pot : ∀ i < T, ∀ g : Score X,
    (H i).avg (fun F => energy (potential hl) (i+1 : ℝ) (F g).val -
      energy (potential hl) (i+1 : ℝ) g.val) ≤ ((i:ℝ)+1)*ρ

def gap (C : Hyp X) (hl : 0 < L) (a : ℝ) (u : Score X) :=
  a*corr C.val u.val - energy (potential hl) a u.val

theorem gap_le (C : Hyp X) (hl : 0 < L) (a : ℝ) (u : Score X) :
    gap C hl a u ≤ L/2 := by
  unfold gap corr energy
  rw [← Law.scale, ← Law.sub]
  exact Law.le _ fun x => by
    dsimp [potential]
    linarith [lower hl (a*u.val x) (C.val x) (C.property.bounded x)]

theorem add_score (C : Hyp X) (hl : 0 < L) (i : ℕ) (u f : Score X) :
    gap C hl i u + corr C.val f.val - corr (predict L i u).val f.val - 1/(2*L) ≤
    gap C hl (i+1) (input i u f) := by
  have h1 : (i+1:ℝ) * corr C.val (input i u f).val =
      i * corr C.val u.val + corr C.val f.val := by
    unfold corr
    rw [← Law.scale, ← Law.scale, ← Law.add]
    apply Law.congr
    intro x
    rw [mul_left_comm, input_eq]
    ring
  have h2 : energy (potential hl) (i+1) (input i u f).val ≤
      energy (potential hl) i u.val + corr (predict L i u).val f.val + 1/(2*L) := by
    unfold energy corr
    conv_rhs => rhs; rw [← (uniform X).const (1/(2*L))]
    rw [← Law.add, ← Law.add]
    apply Law.mono
    intro x
    rw [input_eq]
    exact upper hl _ _ (f.property x)
  unfold gap
  linarith

theorem step {hl : 0 < L} {T i : ℕ} (ok : Accurate H C hl ρ T)
    (hi : i < T) (u f : Score X) :
    gap C hl i u + corr C.val f.val - corr (predict L i u).val f.val - 1/(2*L) -
      2*(i+1:ℝ)*ρ ≤ (H i).avg (fun F => gap C hl (i+1) (F (input i u f))) := by
  let g := input i u f
  have h : (i+1:ℝ)*(corr C.val g.val - (H i).avg (fun F => corr C.val (F g).val)) ≤
      (i+1:ℝ)*ρ := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    conv_lhs => lhs; rw [← (H i).const (corr C.val g.val)]
    rw [← Law.sub]
    refine le_trans ?_ (ok.corr i hi g)
    exact Law.mono _ fun F => by rw [corr_sub]; exact le_abs_self _
  have hp := ok.pot i hi g
  rw [Law.sub, Law.const] at hp
  have ha := add_score C hl i u f
  unfold gap at *
  rw [Law.sub, Law.scale]
  linarith

theorem regret {hl : 0 < L} {T : ℕ} (ok : Accurate H C hl ρ T) (hr : 0 ≤ ρ)
    (f : Score X) :
    T * corr C.val f.val - (∑ i ∈ range T, (states H f i).avg fun u =>
      corr (predict L i u).val f.val) ≤ L/2 + T*(1/(2*L) + 2*T*ρ) := by
  let G := fun i : ℕ => (states H f i).avg (gap C hl i)
  have h0 : G 0 = 0 := by
    simp [G, states, gap, energy, potential, phi, q, clip, Law.const]
  have hT : G T ≤ L/2 := Law.le _ (gap_le _ hl _)
  have h (i : ℕ) (hi : i ∈ range T) :
      corr C.val f.val - ((states H f i).avg fun u => corr (predict L i u).val f.val) -
      (1/(2*L) + 2*T*ρ) ≤ G (i+1) - G i := by
    have hi' := mem_range.mp hi
    have h' := (states H f i).mono fun u => step ok hi' u f
    rw [Law.sub, Law.sub, Law.sub, Law.add, Law.const, Law.const, Law.const] at h'
    have it : (i:ℝ)+1 ≤ T := by exact_mod_cast hi'
    unfold G
    rw [states, Law.avg_bind, Nat.cast_succ]
    simp only [Law.avg_map]
    linarith [mul_le_mul_of_nonneg_right it hr]
  have hs := sum_le_sum h
  rw [sum_range_sub G, h0, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul] at hs
  linarith

theorem trial_risk {l : ℕ} [NeZero l] {hl : 0 < (l:ℝ)}
    (ok : Accurate H C hl ρ (l^2)) (hr : 0 ≤ ρ) (small : ρ ≤ 1/(2*(l:ℝ)^3))
    (f : Score X) :
    (trial H l f).avg (fun h => risk f.val h.val) ≤ risk f.val C.val + 1/l := by
  have h := regret ok hr f
  have hs : 2 * (l:ℝ)^2 * ρ ≤ 1/l := by
    refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2*(l:ℝ)^2)).trans_eq ?_
    field_simp
    ring
  rw [Nat.cast_pow] at h
  simp only [trial, Law.avg_bind, round_risk]
  simp only [risk, Law.div, Law.sub, Law.const]
  rw [corr_comm f.val C.val]
  simp_rw [fun i u => corr_comm f.val (predict l i u).val]
  simp only [uniform, Fintype.card_fin, Nat.cast_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => (states H f i).avg fun u =>
    corr (predict l i u).val f.val)]
  have e : (l:ℝ)/2 + (l:ℝ)^2*(1/(2*(l:ℝ)) + 1/l) = 2*l := by
    field_simp
    ring
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hs) (sq_nonneg _)))
  rw [e] at h'
  have hl' : (l:ℝ)^2 * (1/l) = l := by field_simp; ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(l:ℝ)^2 by positivity)
  rw [mul_div_assoc', mul_sub, mul_div_cancel₀ _ (by positivity : (l:ℝ)^2 ≠ 0)]
  linarith

theorem change_labels {f y : X → ℝ} (h : Hyp X) :
    |risk y h.val - risk f h.val| ≤ l1 (f-y) / 2 := by
  rw [risk, risk, corr_comm y, corr_comm f,
    show ∀ a b : ℝ, (1-a)/2 - (1-b)/2 = (b-a)/2 by intros; ring,
    ← corr_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (corr_bound h.property.bounded _) (by norm_num)

def learn (H : Procedure X) (l : ℕ) [NeZero l] (y : Score X) : Law (Hyp X) :=
  (table y (l^2)).bind (trial H l)

/-- Proposition 5.2. Only the analysis uses the comparator. The trial samples
the round before running it, so unused later rounds can be omitted. -/
theorem criterion {l : ℕ} [NeZero l] {hl : 0 < (l:ℝ)} {α : ℝ}
    (ok : Accurate H C hl ρ (l^2)) (hr : 0 ≤ ρ) (small : ρ ≤ 1/(2*(l:ℝ)^3))
    (budget : 8 ≤ α*l) (y : Score X) :
    (learn H l y).avg (fun h => risk y.val h.val) ≤ risk y.val C.val + α/4 := by
  have hh : 1/(l:ℝ) ≤ α/8 := (div_le_iff₀ hl).mpr (by linarith)
  rw [learn, Law.avg_bind]
  calc
    _ ≤ (table y (l^2)).avg (fun f => risk y.val C.val + 1/l + l1 (f.val-y.val)) := by
      apply Law.mono
      intro f
      have b := (trial H l f).mono (f := fun h => risk y.val h.val - risk f.val h.val)
        (g := fun _ => l1 (f.val-y.val)/2) (fun h => (abs_le.mp (change_labels h)).2)
      rw [Law.sub, Law.const] at b
      linarith [trial_risk ok hr small f,
        (abs_le.mp (change_labels (f := f.val) (y := y.val) C)).1]
    _ ≤ _ := by rw [Law.add, Law.const]; linarith [table_error y l]

end Quadratic
end DNF
