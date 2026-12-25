import DNF.Updates

/-! Removing padding. Average a small number of independent sections of
the stored function. These postprocessing samples require no oracle calls. -/
noncomputable section
open Finset
namespace DNF
variable {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Nonempty Z]

omit [Fintype X] [Nonempty X] in
theorem Law.mean_error (μ : Law X) {f : X → ℝ} (hf : Bounded f) (m : ℕ) [NeZero m] :
    (μ.iid (m^2)).avg (fun v =>
      |(uniform (Fin (m^2))).avg (fun i => f (v i)) - μ.avg f|) ≤ 1/m := by
  let d := fun x => f x - μ.avg f
  have hd : μ.avg d = 0 := by simp [d,Law.sub,Law.const]
  have hv : μ.avg (fun x => d x^2) ≤ 1 := by
    have e (x) : d x^2 = f x^2-2*μ.avg f*f x+μ.avg f^2 := by unfold d; ring
    simp_rw [e,Law.add,Law.sub,Law.scale,Law.const]
    have b : μ.avg (fun x => f x^2) ≤ 1 := μ.le fun x => by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf _)
    nlinarith
  let u := uniform (Fin (m^2))
  have e (v : Fin (m^2) → X) : u.avg (fun i => f (v i)) - μ.avg f =
      (∑ i, d (v i))/(m:ℝ)^2 := by
    calc
      _ = u.avg (fun i => d (v i)) := by simp [d,Law.sub,Law.const]
      _ = _ := by simp [u,uniform]
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_sq_le_sq _ (by positivity)
  refine (Law.sq_avg _ _).trans ?_
  unfold u at e
  simp only [sq_abs,e,div_pow,Law.div,μ.avg_square_sum d hd,Nat.cast_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (m:ℝ)^4)]

namespace Section
variable (e : X × Y ≃ Z) (a : Z → X) (v : Score Z) {m : ℕ} [NeZero m]

def project (s : Fin (m^2) → Y) : Score X :=
  ⟨fun x => (uniform (Fin (m^2))).avg fun i => v.val (e (x,s i)),
    fun _ => (Law.abs_avg _ _).trans (Law.le _ fun _ => v.property _)⟩

def mean (x : X) := (uniform Y).avg fun y => v.val (e (x,y))

omit [Fintype Z] [Nonempty Z] in
theorem deviation (m : ℕ) [NeZero m] :
    ((uniform Y).iid (m^2)).avg (fun s => l1 ((project e v s).val - mean e v)) ≤ 1/m := by
  unfold l1
  rw [← uniform_comm]
  exact Law.le _ fun x => Law.mean_error (uniform Y)
    (f := fun y => v.val (e (x,y))) (fun _ => v.property _) m

variable {H : ℝ} (left : ∀ x y, a (e (x,y)) = x)
include left

theorem corr_mean (P g : X → ℝ) :
    corr P (g-mean e v) = corr (P ∘ a) ((g ∘ a)-v.val) := by
  unfold corr
  rw [← uniform_equiv e,uniform_prod]
  simp only [Function.comp_apply,Pi.sub_apply,left,Law.scale,Law.sub,Law.const,mean]

theorem corr_project (P g : X → ℝ) (hH : 0 ≤ H) (hp : ∀ x, |P x| ≤ H)
    (m : ℕ) [NeZero m] :
    ((uniform Y).iid (m^2)).avg (fun s => |corr P (g-(project e v s).val)|) ≤
      |corr (P ∘ a) ((g ∘ a)-v.val)| + H*(1/m) := by
  let μ := (uniform Y).iid (m^2)
  rw [← corr_mean e a v left]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (deviation e v m) hH))
  rw [← μ.const |corr P (g-mean e v)|,← Law.scale,← Law.add]
  apply Law.mono
  intro s
  have h : |corr P ((project e v s).val-mean e v)| ≤ H*l1 ((project e v s).val-mean e v) := by
    rw [l1,← Law.scale]
    refine (Law.abs_avg _ _).trans (Law.mono _ fun x => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp _) (abs_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl h)
  simp only [corr_sub]
  rw [abs_sub_comm _ (corr P (mean e v))]
  linarith [abs_sub_le (corr P g) (corr P (mean e v)) (corr P (project e v s).val),
    abs_sub_comm (corr P (mean e v)) (corr P (project e v s).val),
    abs_sub_comm (corr P g) (corr P (mean e v))]

omit left [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z] in
theorem jensen (Φ : Potential) (μ : Law X) (f : X → ℝ) :
    Φ.value (μ.avg f) ≤ μ.avg (fun x => Φ.value (f x)) := by
  have h := μ.mono (fun x => Φ.tangent (μ.avg f) (f x))
  rw [Law.sub,Law.mul,Law.sub,Law.const,Law.const] at h
  linarith

theorem energy_project (Φ : Potential) (u : ℝ) (g : X → ℝ) (m : ℕ) [NeZero m] :
    ((uniform Y).iid (m^2)).avg (fun s =>
      energy Φ u (project e v s).val - energy Φ u g) ≤
      energy Φ u v.val - energy Φ u (g ∘ a) := by
  rw [Law.sub,Law.const]
  unfold energy
  conv_rhs => rw [← uniform_equiv e,← uniform_equiv e
    (fun z => Φ.value (u * (g ∘ a) z)),uniform_prod,uniform_prod]
  simp only [Function.comp_apply,left,Law.const]
  apply sub_le_sub _ le_rfl
  rw [← uniform_comm]
  apply Law.mono
  intro x
  let μ := (uniform Y).iid (m^2)
  let w := uniform (Fin (m^2))
  let F := fun y => u*v.val (e (x,y))
  have point (s : Fin (m^2) → Y) :
      Φ.value (u*(project e v s).val x) ≤ w.avg (fun i => Φ.value (F (s i))) := by
    simpa only [project,F,Law.scale] using jensen Φ w (fun i => F (s i))
  refine (μ.mono point).trans_eq ?_
  rw [← uniform_comm]
  unfold μ
  simp_rw [fun i => (uniform Y).iid_coord i (fun y => Φ.value (F y)),Law.const]
  rfl

end Section
end DNF
