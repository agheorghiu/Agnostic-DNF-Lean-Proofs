import DNF.Reverse

/-! Counting without storing a decoder. When a correction makes a term
forced, its mass lands precisely where the uncorrected branch is killed.
We compare these two contributions at each step, weighting each new
assignment by z. An exponential tilt pays for the width threshold. -/
noncomputable section
open Finset Real
namespace DNF.Reverse
open Restriction
variable {n w D : ℕ} {p z : ℝ}

def adjust (T : Pattern n) (z : ℝ) (i : Fin n) (b : Option Bool) :=
  if i ∈ T.vars then
    if b = none then z*exp 1 else event (b = some (T.val i))
  else 1

theorem adj_nonneg (T : Pattern n) (hz : 0 ≤ z) (i : Fin n) (b : Option Bool) :
    0 ≤ adjust T z i b := by
  unfold adjust
  split_ifs <;> first | positivity | exact event_nonneg _

theorem adj_prod (T : Pattern n) (r : Mask n) (h : T.possible r) (z : ℝ) :
    ∏ i, adjust T z i (r i) = z^(T.count r) * exp (T.count r) := by
  have e (i : Fin n) : adjust T z i (r i) =
      if i ∈ (T.rest r).vars then z * exp 1 else 1 := by
    by_cases hi : i ∈ T.vars
    · rcases h i hi with k|k <;> simp [adjust, Pattern.rest, hi, k]
    · simp [adjust, Pattern.rest, hi]
  simp_rw [e]
  rw [prod_ite_mem, univ_inter, prod_const, mul_pow, ← Real.exp_nat_mul, mul_one]
  rfl

private theorem site_bound (T : Pattern n) (hp : 0 < p) (hu : p ≤ 1/2)
    (hw : 0 < (w:ℝ)) (hz : p * z * exp 1 ≤ D / (8*(w:ℝ)))
    (i : Fin n) (b : Option Bool) :
    (∑ a, (wt (1-p) a * adjust T z i a) * event (T.write i a = b)) ≤
      (if i ∈ T.vars then 1+D/(w:ℝ) else 1) * wt (1-p) b := by
  by_cases hi : i ∈ T.vars
  · simp only [Pattern.write, if_pos hi, ← sum_mul]
    by_cases k : some (T.val i) = b
    · rw [← k, event_true rfl, mul_one]
      have e : (∑ a, wt (1-p) a * adjust T z i a) = p*z*exp 1 + (1-p)/2 := by
        rw [Fintype.sum_option, Fintype.sum_bool]
        cases hx : T.val i <;> simp [wt, adjust, hi, hx] <;> ring
      rw [e, wt]
      have h0 : 0 ≤ D/(w:ℝ) := by positivity
      rw [show (D:ℝ) / (8*w) = (D/(w:ℝ))/8 by ring] at hz
      nlinarith
    · rw [event_false k, mul_zero]
      exact mul_nonneg (by positivity) (wt_pos (by linarith) (by linarith) _)
  · simp [Pattern.write, adjust, hi, event, mul_ite]

def random (n : ℕ) (hp : 0 < p) (hu : p ≤ 1/2) : Law (Mask n) :=
  law (β := 1-p) (by linarith) (by linarith) n

private theorem inflow (T : Pattern n) (hp : 0 < p) (hu : p ≤ 1/2)
    (hw : 0 < (w:ℝ)) (ht : T.vars.card ≤ w) (hz : 0 ≤ z)
    (budget : p * z * exp 1 ≤ D / (8*(w:ℝ))) (g : Mask n → ℝ) (hg : ∀ r, 0 ≤ g r) :
    (random n hp hu).avg (fun r => (∏ i, adjust T z i (r i)) * g (T.fill r)) ≤
      exp D * (random n hp hu).avg g := by
  have he : (1 + D/(w:ℝ))^T.vars.card ≤ exp D := by
    calc
      _ ≤ (1 + D/(w:ℝ))^w := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) ht
      _ ≤ (exp (D/(w:ℝ)))^w := pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact add_one_le_exp _) _
      _ = _ := by rw [← exp_nat_mul, mul_div_cancel₀ _ hw.ne']
  unfold random
  rw [density, density, mul_sum]
  simp only [← mul_assoc, ← prod_mul_distrib]
  unfold Pattern.fill
  rw [product_map (fun i a => wt (1-p) a * adjust T z i a) T.write g]
  apply sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_right _ (hg _)
  have hwt := wt_pos (β := 1-p) (by linarith) (by linarith)
  have h := prod_le_prod (s := univ) (fun i _ => sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (hwt _) (adj_nonneg T hz i a)) (event_nonneg _))
    (fun i _ => site_bound T hp hu hw budget i (r i))
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right he (prod_nonneg fun _ _ => hwt _))

theorem weighted (hd : 2 ≤ D) (F : List (Pattern n)) (hp : 0 < p) (hu : p ≤ 1/2)
    (hw : 0 < (w:ℝ)) (width : ∀ T ∈ F, T.vars.card ≤ w) (hz : 0 ≤ z)
    (budget : p * z * exp 1 ≤ D / (8*(w:ℝ))) :
    (random n hp hu).avg (fun r => mass z (expand hd F r)) ≤ 1 := by
  induction F with
  | nil => simp [expand, mass, Law.const]
  | cons T F ih =>
    let μ := random n hp hu
    let K := fun r => mass z (expand hd F r)
    let g := fun r => event (T.forced r) * K r
    let A := fun r : Mask n => ∏ i, adjust T z i (r i)
    have hg (r) : 0 ≤ g r := mul_nonneg (event_nonneg _) (mass_nonneg hz _)
    have hA (r) : 0 ≤ A r := prod_nonneg fun _ _ => adj_nonneg _ hz _ _
    have h := inflow T hp hu hw (width T List.mem_cons_self) hz budget g hg
    have point (r : Mask n) :
        exp D * mass z (expand hd (T::F) r) ≤
        exp D * (K r - g r) + A r * g (T.fill r) := by
      have hn := mul_nonneg (hA r) (hg (T.fill r))
      rw [expand]
      split
      · rename_i hf
        simpa [mass, g, hf] using hn
      rename_i hf
      have h0 : g r = 0 := by simp [g, hf]
      rw [h0, sub_zero]
      split
      · rename_i hit
        split
        · simp only [mass, List.map_map, Function.comp_def, attach]
          exact le_add_of_nonneg_right hn
        · rename_i wide
          have hD : (D:ℝ) ≤ T.count r := by exact_mod_cast (le_of_not_gt wide)
          have he := exp_le_exp.mpr hD
          have add (l k : List (Atom n D)) : mass z (l++k) = mass z l + mass z k := by
            simp [mass]
          have eq : g (T.fill r) = K (T.fill r) := by simp [g, T.forced_fill]
          rw [add, mass_correct, mul_add, eq]
          apply add_le_add le_rfl
          unfold A
          rw [adj_prod T r hit, mul_left_comm (exp _), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right he (mass_nonneg hz _)) (pow_nonneg hz _)
      · exact le_add_of_nonneg_right hn
    have h1 := μ.mono point
    rw [Law.scale, Law.add, Law.scale, Law.sub] at h1
    refine le_trans ?_ (ih (fun U hu => width U (List.mem_cons_of_mem _ hu)))
    apply le_of_mul_le_mul_left _ (exp_pos D)
    change exp D * _ ≤ exp D * μ.avg K
    change μ.avg (fun r => A r * g (T.fill r)) ≤ exp D * μ.avg g at h
    linarith

def number (v : ℕ) (l : List (Atom n D)) := (l.map fun a => event (a.fixes = v)).sum

theorem number_zero (l : List (Atom n D)) : number 0 l = mass 0 l := by
  unfold number mass
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases h : a.fixes = 0
  · simp [h]
  · rw [event_false h, zero_pow h]

theorem number_bound (l : List (Atom n D)) (v : ℕ) (hz : 0 ≤ z) :
    z^v * number v l ≤ mass z l := by
  unfold number mass
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro a _
  by_cases h : a.fixes = v
  · simp [h]
  · rw [event_false h, mul_zero]; positivity

theorem mass_one (l : List (Atom n D)) : mass 1 l = l.length := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    simp only [mass, List.map_cons, List.sum_cons, one_pow, List.length_cons, Nat.cast_succ] at *
    linarith

/-- Lemma 6.1. Width `w` can be taken to be any upper bound.
`Atom.width` and `Atom.unit` certify every summand, including repeated ones. -/
theorem reverse_expansion (hd : 2 ≤ D) (F : List (Pattern n)) (hp : 0 < p) (hu : p ≤ 1/2)
    (width : ∀ T ∈ F, T.vars.card ≤ w) :
    (∀ r x, value (expand hd F r) x = cnf F (complete r x)) ∧
    (∀ r, number 0 (expand hd F r) ≤ 1) ∧
    (∀ v : ℕ, (random n hp hu).avg (fun r => number v (expand hd F r)) ≤
      (8 * exp 1 * p * w / D)^v) ∧
    (64*p*w ≤ D → (random n hp hu).avg (fun r => ((expand hd F r).length : ℝ)) ≤ 2) := by
  refine ⟨identity hd F, fun r => by rw [number_zero]; exact zero_count hd F r, ?_, ?_⟩
  all_goals
    by_cases hw : w = 0
    · subst w
      cases F with
      | nil =>
        first
        | intro v; cases v <;> simp [expand,number,Law.const]
        | simp [expand,Law.const]
      | cons T F =>
        have empty : T.vars = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (width T (by simp)))
        have forced (r : Mask n) : T.forced r := by simp [Pattern.forced,empty]
        simp [expand,forced,number,Law.const]
    have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr (by omega)
    have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  · intro v
    let z := (D:ℝ)/(8*exp 1*p*w)
    have hz : 0 < z := by unfold z; positivity
    have k : p*z*exp 1 ≤ D/(8*(w:ℝ)) := by
      unfold z
      exact le_of_eq (by field_simp; ring)
    have h := weighted hd F hp hu hw' width hz.le k
    apply le_of_mul_le_mul_left _ (pow_pos hz v)
    rw [← mul_pow, show z*(8*exp 1*p*w/D) = 1 by unfold z; field_simp, one_pow,
      ← Law.scale]
    exact ((random n hp hu).mono fun r => number_bound _ v hz.le).trans h
  · intro h
    have he : exp 1 ≤ 4 := by
      have h1 := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/2) (by norm_num)
      norm_num at h1
      rw [show (1:ℝ)=1/2+1/2 by norm_num, exp_add]
      nlinarith [exp_pos (1/2)]
    have k : p*1*exp 1 ≤ D/(8*(w:ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hp.le hw'.le)]
    simpa only [mass_one] using (weighted hd F hp hu hw' width zero_le_one k).trans
      (show (1:ℝ) ≤ 2 by norm_num)

end DNF.Reverse
