import DNF.Law

/-! Section 4. Each direction has a separate type of block strings and of
outside assignments. The same line tape is used on every parallel line. -/
noncomputable section
open Finset
namespace DNF

structure Potential where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  tangent : ∀ x y, value x - value y ≤ (x-y) * slope x
  mono : Monotone slope
  bound : Bounded slope

variable {X A : Type} {κ : ℕ}

def energy [Fintype X] [Nonempty X] (Φ : Potential) (a : ℝ) (f : X → ℝ) :=
  (uniform X).avg fun x => Φ.value (a * f x)

theorem diff_le_two {f g : X → ℝ} (hf : Bounded f) (hg : Bounded g) (x : X) :
    |(f-g) x| ≤ 2 := by
  simp only [Pi.sub_apply]
  linarith [abs_sub (f x) (g x), hf x, hg x]

theorem abs_corr_le [Fintype X] [Nonempty X] {P f g : X → ℝ} {H : ℝ}
    (hP : ∀ x, |P x| ≤ H) (hf : Bounded f) (hg : Bounded g) :
    |corr P (f - g)| ≤ 2*H := by
  refine ((uniform _).abs_avg _).trans ((uniform _).le fun x => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul (diff_le_two hf hg x) (hP x) (abs_nonneg _) (by norm_num)

structure Rep (Q : (A → ℝ) → Prop) (P : A → ℝ) where
  n : ℕ
  c : Fin n → ℝ
  test : Fin n → A → ℝ
  allowed : ∀ i, Q (test i)
  err : A → ℝ
  decomp : ∀ x, P x = (∑ i, c i * test i x) + err x

namespace Rep
variable {Q : (A → ℝ) → Prop} {P : A → ℝ} (r : Rep Q P)

def weight := ∑ i, |r.c i|

theorem weight_nonneg : 0 ≤ r.weight := sum_nonneg fun _ _ => abs_nonneg _

variable [Fintype A] [Nonempty A]

theorem match_bound {f g : A → ℝ} {η : ℝ} (hf : Bounded f) (hg : Bounded g)
    (ok : ∀ q, Q q → |corr (f-g) q| ≤ η) :
    |corr P (f-g)| ≤ η*r.weight + 2*l1 r.err := by
  have hd : corr P (f-g) = (∑ i, r.c i * corr (f-g) (r.test i)) + corr (f-g) r.err := by
    rw [corr_comm]
    conv_lhs =>
      unfold corr
      arg 2
      ext x
      rhs
      rw [r.decomp]
    simp only [mul_add, mul_sum, Law.add, Law.sum, corr]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← Law.scale]
    apply Law.congr
    intro x
    ring
  rw [hd]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [weight, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ok _ (r.allowed i)) (abs_nonneg _)
  · refine ((uniform _).abs_avg _).trans ?_
    rw [l1, ← Law.scale]
    apply Law.mono
    intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (diff_le_two hf hg x) (abs_nonneg _)
end Rep

structure Line (A : Type) (κ : ℕ) where
  site : Fin κ → A
  eval : (Fin κ → ℝ) → A → ℝ
  safe : ∀ v, Bounded v → Bounded (eval v)

namespace Line
def run (l : Line A κ) (f : A → ℝ) := l.eval (fun j => f (l.site j))

theorem bounded (l : Line A κ) {f : A → ℝ} (h : Bounded f) : Bounded (l.run f) :=
  l.safe _ fun _ => h _

variable [Fintype A] [Nonempty A]

def Matches (Q : (A → ℝ) → Prop) (η : ℝ) (f : A → ℝ) (l : Line A κ) :=
  ∀ q, Q q → |corr (f-l.run f) q| ≤ η

def Calibrated (η : ℝ) (f : A → ℝ) (l : Line A κ) :=
  ∀ ψ : ℝ → ℝ, Monotone ψ → Bounded ψ →
    |corr (f-l.run f) (fun x => ψ (l.run f x))| ≤ η

theorem error (μ : Law (Line A κ)) {Q : (A → ℝ) → Prop}
    {P f : A → ℝ} {H η : ℝ} (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hP : ∀ x, |P x| ≤ H) (hf : Bounded f)
    (ok : μ.prob (fun l => ¬ Matches Q η f l) ≤ η) (r : Rep Q P) :
    μ.avg (fun l => |corr P (f - l.run f)|) ≤ η*r.weight + 2*l1 r.err + 2*H*η :=
  μ.on_success (add_nonneg (mul_nonneg hη r.weight_nonneg)
    (mul_nonneg (by norm_num) ((uniform _).ge fun _ => abs_nonneg _))) (by positivity)
    (fun l hl => r.match_bound hf (l.bounded hf) hl)
    (fun l => abs_corr_le hP hf (l.bounded hf)) ok

theorem potential (μ : Law (Line A κ)) (Φ : Potential)
    {f : A → ℝ} {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hf : Bounded f)
    (ok : μ.prob (fun l => ¬ Calibrated η f l) ≤ η) :
    μ.avg (fun l => energy Φ a (l.run f) - energy Φ a f) ≤ 3*a*η := by
  let ψ := fun t => Φ.slope (a*t)
  have mono : Monotone ψ := fun _ _ h => Φ.mono (mul_le_mul_of_nonneg_left h ha)
  have bd : Bounded ψ := fun _ => Φ.bound _
  have inc (l : Line A κ) :
      energy Φ a (l.run f) - energy Φ a f ≤
      a * |corr (f-l.run f) (fun x => ψ (l.run f x))| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (neg_le_abs _) ha)
    unfold energy corr
    rw [← Law.sub, ← Law.neg, ← Law.scale]
    apply Law.mono
    intro x
    refine (Φ.tangent _ _).trans_eq ?_
    simp only [ψ, Pi.sub_apply]
    ring
  rw [show 3*a*η = a*η + 2*a*η by ring]
  apply μ.on_success (p := Calibrated η f) (by positivity) (by positivity) _ _ ok
  · exact fun l h => (inc l).trans (mul_le_mul_of_nonneg_left (h _ mono bd) ha)
  · intro l
    have h := abs_corr_le (P := fun x => ψ (l.run f x)) (H := 1)
      (fun x => bd _) hf (l.bounded hf)
    rw [corr_comm] at h
    exact (inc l).trans (by nlinarith)
end Line

/-- `join (z,u)` fills the block with `u` and the other blocks with `z`. -/
structure Block (X : Type) (κ : ℕ) where
  A : Type
  Z : Type
  [finA : Fintype A]
  [finZ : Fintype Z]
  [neA : Nonempty A]
  [neZ : Nonempty Z]
  join : Z × A ≃ X
  tape : Law (Line A κ)

attribute [instance] Block.finA Block.finZ Block.neA Block.neZ

namespace Block
variable (B : Block X κ)

def slice (f : X → ℝ) (z : B.Z) (u : B.A) := f (B.join (z,u))

def applyLine (l : Line B.A κ) (f : X → ℝ) (x : X) :=
  l.run (B.slice f (B.join.symm x).1) (B.join.symm x).2

theorem safe (l : Line B.A κ) {f : X → ℝ} (hf : Bounded f) :
    Bounded (B.applyLine l f) :=
  fun _ => l.bounded (f := B.slice f _) (fun _ => hf _) _

theorem slice_apply (l : Line B.A κ) (f : X → ℝ) (z : B.Z) :
    B.slice (B.applyLine l f) z = l.run (B.slice f z) := by
  funext u
  simp [slice, applyLine]

variable [Fintype X] [Nonempty X]

theorem avg_slice (f : X → ℝ) :
    (uniform X).avg f = (uniform B.Z).avg fun z => (uniform B.A).avg (B.slice f z) := by
  rw [← uniform_equiv B.join, uniform_prod]
  rfl

theorem corr_slice (P f : X → ℝ) :
    corr P f = (uniform B.Z).avg fun z => corr (B.slice P z) (B.slice f z) :=
  B.avg_slice _

structure Evidence (P : X → ℝ) (η : ℝ) where
  Q : (B.A → ℝ) → Prop
  rep : ∀ z, Law (Rep Q (B.slice P z))
  match_ok : ∀ f, Bounded f → B.tape.prob (fun l => ¬ Line.Matches Q η f l) ≤ η

def Calibration (η : ℝ) := ∀ f, Bounded f →
  B.tape.prob (fun l => ¬ Line.Calibrated η f l) ≤ η

variable {P : X → ℝ} {η H : ℝ}
def Evidence.weight {B : Block X κ} (e : B.Evidence P η) :=
  (uniform B.Z).avg fun z => (e.rep z).avg Rep.weight
def Evidence.error {B : Block X κ} (e : B.Evidence P η) :=
  (uniform B.Z).avg fun z => (e.rep z).avg fun r => l1 r.err

theorem step_corr (e : B.Evidence P η) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hP : ∀ x, |P x| ≤ H) {f : X → ℝ} (hf : Bounded f) :
    B.tape.avg (fun l => |corr P (f-B.applyLine l f)|) ≤
      η * e.weight + 2 * e.error + 2 * H * η := by
  let D := fun z (l : Line B.A κ) => corr (B.slice P z) (B.slice f z - l.run (B.slice f z))
  calc
    _ ≤ B.tape.avg (fun l => (uniform B.Z).avg fun z => |D z l|) := by
      apply Law.mono
      intro l
      rw [B.corr_slice]
      have eq (z : B.Z) : B.slice (f-B.applyLine l f) z =
          B.slice f z - l.run (B.slice f z) := by
        rw [← B.slice_apply]; rfl
      simp_rw [eq]
      exact (uniform B.Z).abs_avg _
    _ = (uniform B.Z).avg (fun z => B.tape.avg fun l => |D z l|) :=
      (uniform_comm B.tape (fun z l => |D z l|)).symm
    _ ≤ (uniform B.Z).avg (fun z => (e.rep z).avg fun r =>
        η*r.weight + 2*l1 r.err + 2*H*η) := by
      apply Law.mono
      intro z
      have hz : Bounded (B.slice f z) := fun _ => hf _
      exact (e.rep z).ge fun r => Line.error B.tape hH hη (fun _ => hP _)
        hz (e.match_ok _ hz) r
    _ = _ := by simp only [Evidence.weight, Evidence.error, Law.add, Law.scale, Law.const]

theorem step_potential (Φ : Potential) (cal : B.Calibration η)
    {a : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) {f : X → ℝ} (hf : Bounded f) :
    B.tape.avg (fun l => energy Φ a (B.applyLine l f) - energy Φ a f) ≤ 3*a*η := by
  have split (g : X → ℝ) : energy Φ a g =
      (uniform B.Z).avg (fun z => energy Φ a (B.slice g z)) := B.avg_slice _
  simp_rw [split, ← Law.sub, B.slice_apply]
  rw [← uniform_comm]
  exact Law.le _ fun z => Line.potential _ Φ ha hη (fun _ => hf _)
    (cal (B.slice f z) (fun _ => hf _))
end Block

end DNF
