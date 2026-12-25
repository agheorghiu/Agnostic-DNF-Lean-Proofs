import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Finite random choices, represented by their expectation operators.
`bind` samples the first law before choosing the second. In particular it
does not require every possible predictor to be a member of a finite type. -/
noncomputable section
open Finset
namespace DNF

structure Law (X : Type*) where
  avg : (X → ℝ) → ℝ
  mono : ∀ {f g : X → ℝ}, (∀ x, f x ≤ g x) → avg f ≤ avg g
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f g : X → ℝ, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ (c : ℝ) (f : X → ℝ), avg (fun x => c * f x) = c * avg f

namespace Law
variable {X Y I : Type*} (μ : Law X)

def point (x : X) : Law X where
  avg f := f x
  mono h := h x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl

def bind (k : X → Law Y) : Law Y where
  avg f := μ.avg fun x => (k x).avg f
  mono h := μ.mono fun x => (k x).mono h
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]

def map (k : X → Y) : Law Y := μ.bind fun x => point (k x)

@[simp] theorem avg_bind (k : X → Law Y) (f : Y → ℝ) :
    (μ.bind k).avg f = μ.avg (fun x => (k x).avg f) := rfl

@[simp] theorem avg_map (k : X → Y) (f : Y → ℝ) :
    (μ.map k).avg f = μ.avg (fun x => f (k x)) := rfl

@[simp] theorem avg_point (x : X) (f : X → ℝ) : (point x).avg f = f x := rfl

theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : μ.avg f = μ.avg g :=
  congrArg μ.avg (funext h)

theorem neg (f : X → ℝ) : μ.avg (fun x => -f x) = - μ.avg f := by
  simpa using μ.scale (-1) f

theorem sub (f g : X → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [sub_eq_add_neg, μ.add, μ.neg]

theorem mul (f : X → ℝ) (c : ℝ) :
    μ.avg (fun x => f x * c) = μ.avg f * c := by
  simp only [mul_comm _ c, μ.scale]

theorem div (f : X → ℝ) (c : ℝ) :
    μ.avg (fun x => f x / c) = μ.avg f / c := by
  simp only [div_eq_mul_inv, μ.mul]

theorem sum (s : Finset I) (f : I → X → ℝ) :
    μ.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ.const]
  | @insert i s hi ih => simp only [sum_insert hi, μ.add, ih]

theorem le {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : μ.avg f ≤ c :=
  (μ.mono (g := fun _ => c) h).trans_eq (μ.const c)

theorem ge {f : X → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ μ.avg f :=
  (μ.const c).symm.le.trans (μ.mono h)

theorem abs_avg (f : X → ℝ) : |μ.avg f| ≤ μ.avg (fun x => |f x|) := by
  refine abs_le.mpr ⟨neg_le.mp ?_, μ.mono fun x => le_abs_self _⟩
  rw [← μ.neg]
  exact μ.mono fun x => neg_le_abs _

theorem sq_avg (f : X → ℝ) : μ.avg f ^ 2 ≤ μ.avg (fun x => f x ^ 2) := by
  have h := μ.ge (f := fun x => f x ^ 2 - (2 * μ.avg f) * f x + μ.avg f ^ 2)
    (c := 0) fun x => by
      dsimp
      nlinarith [sq_nonneg (f x - μ.avg f)]
  rw [μ.add, μ.sub, μ.scale, μ.const] at h
  linarith

open Classical in
def prob (p : X → Prop) : ℝ := μ.avg (fun x => if p x then 1 else 0)

theorem prob_nonneg (p : X → Prop) : 0 ≤ μ.prob p := by
  unfold prob
  exact μ.ge fun _ => by split <;> norm_num

theorem prob_le_one (p : X → Prop) : μ.prob p ≤ 1 := by
  unfold prob
  exact μ.le fun _ => by split <;> norm_num

theorem prob_mono {p q : X → Prop} (h : ∀ x, p x → q x) : μ.prob p ≤ μ.prob q := by
  unfold prob
  apply μ.mono
  intro x
  by_cases hp : p x
  · simp [hp, h x hp]
  · by_cases hq : q x <;> simp [hp, hq]

theorem prob_not (p : X → Prop) :
    μ.prob (fun x => ¬ p x) = 1 - μ.prob p := by
  unfold prob
  conv_rhs => lhs; rw [← μ.const 1]
  rw [← μ.sub]
  apply μ.congr
  intro x
  split_ifs <;> simp_all

theorem union_le (p q : X → Prop) :
    μ.prob (fun x => p x ∨ q x) ≤ μ.prob p + μ.prob q := by
  unfold prob
  rw [← μ.add]
  apply μ.mono
  intro x
  by_cases h : p x <;> by_cases k : q x <;> simp [h, k]

theorem markov {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    t * μ.prob (fun x => t ≤ f x) ≤ μ.avg f := by
  unfold prob
  rw [← μ.scale]
  apply μ.mono
  intro x
  split <;> simp [*, hf]

theorem on_success {p : X → Prop} {f : X → ℝ} {c d ε : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (good : ∀ x, p x → f x ≤ c)
    (bad : ∀ x, f x ≤ d) (fail : μ.prob (fun x => ¬ p x) ≤ ε) :
    μ.avg f ≤ c + d * ε := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left fail hd))
  unfold prob
  rw [← μ.scale, ← μ.const c, ← μ.add]
  apply μ.mono
  intro x
  by_cases hp : p x
  · simpa [hp] using good x hp
  · simpa [hp] using (bad x).trans (le_add_of_nonneg_left hc)

end Law

def uniform (X : Type*) [Fintype X] [Nonempty X] : Law X where
  avg f := (∑ x, f x) / Fintype.card X
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
  const c := by
    have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
    simp [mul_comm, h]
  add f g := by rw [sum_add_distrib, add_div]
  scale c f := by rw [← Finset.mul_sum, mul_div_assoc]

variable {X Y : Type*} [Fintype X] [Nonempty X]

theorem uniform_comm (μ : Law Y) (f : X → Y → ℝ) :
    (uniform X).avg (fun x => μ.avg (f x)) =
      μ.avg (fun y => (uniform X).avg (fun x => f x y)) := by
  simp only [uniform, μ.div, μ.sum]

theorem uniform_equiv [Fintype Y] [Nonempty Y] (e : X ≃ Y) (f : Y → ℝ) :
    (uniform X).avg (fun x => f (e x)) = (uniform Y).avg f := by
  simp only [uniform, e.sum_comp f, Fintype.card_congr e]

theorem uniform_prod [Fintype Y] [Nonempty Y] (f : X × Y → ℝ) :
    (uniform (X × Y)).avg f =
    (uniform X).avg (fun x => (uniform Y).avg (fun y => f (x,y))) := by
  simp only [uniform, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev, mul_assoc]

theorem uniform_pi {I : Type*} [Fintype I] [DecidableEq I] (f : I → X → ℝ) :
    (uniform (I → X)).avg (fun x => ∏ i, f i (x i)) =
      ∏ i, (uniform X).avg (f i) := by
  simp only [uniform, ← Fintype.prod_sum, Finset.prod_div_distrib,
    Fintype.card_fun, Nat.cast_pow, prod_const, card_univ]

def corr (f g : X → ℝ) := (uniform X).avg (fun x => f x * g x)
def l1 (f : X → ℝ) := (uniform X).avg (fun x => |f x|)
def risk (y f : X → ℝ) := (1 - corr y f) / 2
def Bounded {A : Type*} (f : A → ℝ) := ∀ x, |f x| ≤ 1
def Sign {A : Type*} (f : A → ℝ) := ∀ x, f x = 1 ∨ f x = -1
def sgn (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1
def clip (r : ℝ) : ℝ := max (-1) (min r 1)

theorem sign_sgn {A : Type*} (f : A → ℝ) : Sign (fun x => sgn (f x)) := by
  intro x
  dsimp [sgn]
  split <;> simp

omit [Fintype X] [Nonempty X] in
theorem Sign.bounded {f : X → ℝ} (h : Sign f) : Bounded f := by
  intro x
  rcases h x with h | h <;> simp [h]

theorem clip_bound (r : ℝ) : |clip r| ≤ 1 := by
  simp [clip, abs_le]

theorem corr_comm (f g : X → ℝ) : corr f g = corr g f :=
  (uniform X).congr fun _ => mul_comm _ _

theorem corr_sub (f g h : X → ℝ) :
    corr f (g - h) = corr f g - corr f h := by
  simp only [corr, Pi.sub_apply, mul_sub, Law.sub]

theorem corr_bound {f : X → ℝ} (hf : Bounded f) (g : X → ℝ) :
    |corr f g| ≤ l1 g := by
  refine ((uniform X).abs_avg _).trans ((uniform X).mono fun x => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf x)

theorem risk_bounds {y h : X → ℝ} (hy : Bounded y) (hh : Bounded h) :
    0 ≤ risk y h ∧ risk y h ≤ 1 := by
  have hc := abs_le.mp ((corr_bound hy h).trans ((uniform X).le hh))
  unfold risk
  constructor <;> linarith

end DNF
