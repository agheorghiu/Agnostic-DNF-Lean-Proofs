import DNF.Restrictions

/-! Lemma 6.2. We sum over all preimages of the filled restriction at once;
this avoids recording the set of formerly free positions explicitly. -/
noncomputable section
open Finset
namespace DNF
open Restriction

structure Pattern (n : ℕ) where
  vars : Finset (Fin n)
  val : Word n

namespace Pattern
variable {m n t : ℕ} {β : ℝ}

def holds (T : Pattern n) (x : Word n) := ∀ i ∈ T.vars, x i = T.val i
def forced (T : Pattern n) (r : Mask n) := ∀ i ∈ T.vars, r i = some (T.val i)
def write (T : Pattern n) (i : Fin n) (b : Option Bool) :=
  if i ∈ T.vars then some (T.val i) else b
def fill (T : Pattern n) (r : Mask n) : Mask n := fun i => T.write i (r i)

theorem forced_holds {T : Pattern n} {r : Mask n} {x : Word n}
    (h : T.forced r) (hx : agrees r x) : T.holds x :=
  fun i hi => hx i _ (h i hi)

theorem agree_fill {T : Pattern n} {r : Mask n} {x : Word n}
    (h : T.holds x) (hx : agrees r x) : agrees (T.fill r) x := by
  intro i b hb
  by_cases hi : i ∈ T.vars
  · rw [fill, write, if_pos hi, Option.some.injEq] at hb
    exact (h i hi).trans hb
  · rw [fill, write, if_neg hi] at hb
    exact hx _ _ hb

theorem forced_fill (T : Pattern n) (r : Mask n) : T.forced (T.fill r) :=
  fun _ hi => if_pos hi

theorem probability (T : Pattern n) :
    (uniform (Word n)).prob T.holds = (1/2:ℝ)^T.vars.card := by
  have e (x : Word n) : event (T.holds x) =
      ∏ i, event (i ∈ T.vars → x i = T.val i) := (prod_event _).symm
  rw [prob_event]
  simp_rw [e]
  rw [uniform_pi (fun i b => event (i ∈ T.vars → b = T.val i))]
  have h (i : Fin n) :
      (uniform Bool).avg (fun b => event (i ∈ T.vars → b = T.val i)) =
        if i ∈ T.vars then (1/2:ℝ) else 1 := by
    by_cases hi : i ∈ T.vars <;> cases k : T.val i <;>
      norm_num [hi, k, uniform, Fintype.sum_bool, event]
  simp_rw [h]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem fill_bound (h : 0 < β) (hu : β ≤ 1) (T : Pattern n) (p : Mask n → Prop) :
    (law h.le hu n).prob (fun r => p (T.fill r)) ≤
      (2/β)^T.vars.card * (law h.le hu n).prob p := by
  have site (i : Fin n) (b : Option Bool) :
      (∑ v, wt β v * event (T.write i v = b)) ≤
        (if i ∈ T.vars then 2/β else 1) * wt β b := by
    by_cases hi : i ∈ T.vars
    · simp only [write, if_pos hi, ← sum_mul, wt_sum, one_mul]
      by_cases he : some (T.val i) = b
      · rw [← he, event_true rfl, wt]
        exact le_of_eq (by field_simp)
      · rw [event_false he]
        exact mul_nonneg (by positivity) (wt_pos h.le hu _)
    · simp [write, hi, event, mul_ite]
  rw [prob_event, prob_event, density, density]
  unfold fill
  rw [product_map (fun _ => wt β) T.write (fun r => event (p r)), mul_sum]
  apply sum_le_sum
  intro r _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (event_nonneg _)
  have d := prod_le_prod (s := univ)
    (fun i _ => sum_nonneg fun b _ => mul_nonneg (wt_pos h.le hu b)
      (event_nonneg (T.write i b = r i))) (fun i _ => site i (r i))
  rwa [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const] at d

def first (F : Fin m → Pattern n) (i : Fin m) (x : Word n) :=
  (F i).holds x ∧ ∀ j < i, ¬ (F j).holds x

def firstForced (F : Fin m → Pattern n) (i : Fin m) (r : Mask n) :=
  (F i).forced r ∧ ∀ j < i, ¬ (F j).forced r

theorem decode (F : Fin m → Pattern n) (i : Fin m) (r : Mask n)
    (hr : useful (first F i) r) : firstForced F i ((F i).fill r) := by
  obtain ⟨x,hx,hi,hj⟩ := hr
  exact ⟨forced_fill _ _, fun j lt hf => hj j lt (forced_holds hf (agree_fill hi hx))⟩

theorem first_hit (F : Fin m → Pattern n) (width : ∀ i, (F i).vars.card ≤ t)
    (h : 0 < β) (hu : β ≤ 1) :
    ∑ i, ((uniform _).prob (first F i))^β ≤ (2/β)^t := by
  let μ := law h.le hu n
  have ex : ∑ i, μ.prob (firstForced F i) ≤ 1 := by
    apply prob_disjoint
    intro r i j hi hj
    rcases lt_trichotomy i j with k|k|k
    · exact (hj.2 _ k hi.1).elim
    · exact k
    · exact (hi.2 _ k hj.1).elim
  calc
    _ ≤ ∑ i, (2/β)^t * μ.prob (firstForced F i) := by
      apply sum_le_sum
      intro i _
      refine (projection h hu _).trans ((μ.prob_mono (decode F i)).trans ?_)
      refine (fill_bound h hu (F i) (firstForced F i)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ((one_le_div h).mpr (by linarith)) (width i)) (μ.prob_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) ex

end Pattern
end DNF
