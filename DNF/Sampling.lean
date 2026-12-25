import DNF.Law
import Mathlib.Algebra.BigOperators.Fin

/-! Independent draws, noisy labels, and sign rounding. The table can be
viewed as a sequence of independent random sign functions. -/
noncomputable section
open Finset
namespace DNF
namespace Law
variable {X I : Type*}

def mix (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (μ ν : Law X) : Law X where
  avg f := p * μ.avg f + (1-p) * ν.avg f
  mono h := add_le_add (mul_le_mul_of_nonneg_left (μ.mono h) hp)
    (mul_le_mul_of_nonneg_left (ν.mono h) (sub_nonneg.mpr hq))
  const c := by rw [μ.const, ν.const]; ring
  add f g := by rw [μ.add, ν.add]; ring
  scale c f := by rw [μ.scale, ν.scale]; ring

def iid (μ : Law X) : (n : ℕ) → Law (Fin n → X)
  | 0 => point Fin.elim0
  | n+1 => μ.bind fun x => (iid μ n).map fun v => Fin.cons (α := fun _ => X) x v

theorem independent (μ : Law X) {n : ℕ} (f : Fin n → X → ℝ) :
    (μ.iid n).avg (fun v => ∏ i, f i (v i)) = ∏ i, μ.avg (f i) := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    simp only [iid, avg_bind, avg_map, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Law.scale, ih (fun i => f i.succ), Law.mul]

theorem all_iid (μ : Law X) (p : X → Prop) (n : ℕ) :
    (μ.iid n).prob (fun v => ∀ i, p (v i)) = (μ.prob p)^n := by
  classical
  have eq (v : Fin n → X) : @ite ℝ (∀ i, p (v i)) (Classical.propDecidable _) 1 0 =
      ∏ i, if p (v i) then (1:ℝ) else 0 := by
    split
    · rename_i h; simp [h]
    · rename_i h; push_neg at h
      obtain ⟨i, hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  unfold prob
  refine Eq.trans ((μ.iid n).congr eq) ?_
  rw [independent μ (fun (_ : Fin n) x => if p x then 1 else 0)]
  simp

theorem union_bound (μ : Law X) [Fintype I] (p : I → X → Prop) :
    μ.prob (fun x => ∃ i, p i x) ≤ ∑ i, μ.prob (p i) := by
  classical
  unfold prob
  rw [← μ.sum]
  apply μ.mono
  intro x
  have h (i : I) (_ : i ∈ univ) : (0:ℝ) ≤ if p i x then 1 else 0 := by split <;> simp
  split
  · rename_i he
    obtain ⟨i,hi⟩ := he
    simpa [hi] using single_le_sum h (mem_univ i)
  · exact sum_nonneg h

theorem avg_square_sum (μ : Law X) (f : X → ℝ) (h : μ.avg f = 0) (n : ℕ) :
    (μ.iid n).avg (fun v => (∑ i, f (v i))^2) =
    n * μ.avg (fun x => f x ^ 2) := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    simp only [iid, avg_bind, avg_map, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      add_sq, Law.add, Law.const, Law.scale, ih, Law.mul, h, Nat.cast_succ]
    ring

variable [Fintype X]

def weighted (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1) : Law X where
  avg f := ∑ x, w x * f x
  mono h := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  const c := by rw [← sum_mul, total, one_mul]
  add f g := by simp only [mul_add, sum_add_distrib]
  scale c f := by simp only [mul_sum]; exact sum_congr rfl fun i _ => by ring

def products [Fintype I] [DecidableEq I] (w : I → X → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (total : ∀ i, ∑ x, w i x = 1) : Law (I → X) :=
  weighted (fun x => ∏ i, w i (x i)) (fun _ => prod_nonneg fun _ _ => hw _ _)
    (by rw [← Fintype.prod_sum w]; simp [total])

theorem products_avg [Fintype I] [DecidableEq I] (w : I → X → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (total : ∀ i, ∑ x, w i x = 1) (f : I → X → ℝ) :
    (products w hw total).avg (fun x => ∏ i, f i (x i)) =
      ∏ i, ∑ x, w i x * f i x := by
  simp only [products, weighted, ← prod_mul_distrib, Fintype.prod_sum]

theorem marginal [Fintype I] [DecidableEq I] (w : I → X → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (total : ∀ i, ∑ x, w i x = 1) (i : I) (f : X → ℝ) :
    (products w hw total).avg (fun x => f (x i)) = ∑ b, w i b * f b := by
  have h := products_avg w hw total (fun j b => if i = j then f b else 1)
  have e (j : I) : (∑ b, w j b * (if i = j then f b else 1)) =
      if i = j then (∑ b, w j b * f b) else 1 := by
    by_cases he : i = j <;> simp [he, total]
  simpa only [e, Fintype.prod_ite_eq] using h

end Law

abbrev Score (X : Type) := {f : X → ℝ // Bounded f}
abbrev Hyp (X : Type) := {f : X → ℝ // Sign f}
variable {X : Type}

/-- A continuous uniform cut is only observed through finitely many comparisons.
This finite distribution exactly reproduces their joint law. -/
private theorem cuts (S : Finset ℝ) (a : ℝ) (ha : a ≤ 1)
    (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ 1) :
    ∃ μ : Law ℝ, ∀ x, x ∈ S ∨ x = a → (1-a)*μ.prob (· ≤ x) = x-a := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨m,hm,hle⟩ := exists_min_image S id ne
      obtain ⟨ham,hm1⟩ := hs m hm
      obtain ⟨ν,hν⟩ := ih (S.erase m) (erase_ssubset hm) m hm1
        (fun x hx => ⟨hle _ (mem_of_mem_erase hx), (hs _ (mem_of_mem_erase hx)).2⟩)
      by_cases h : a = 1
      · refine ⟨Law.point 1, fun x hx => ?_⟩
        rw [h, sub_self, zero_mul]
        rcases hx with hx|rfl
        · linarith [(hs x hx).1, (hs x hx).2]
        · linarith
      have hpos : 0 < 1-a := sub_pos.mpr (lt_of_le_of_ne ha h)
      let p := (m-a)/(1-a)
      have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr ham) hpos.le
      have hq : p ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hp' : (1-a)*p = m-a := mul_div_cancel₀ _ hpos.ne'
      have hq' : (1-a)*(1-p) = 1-m := by linarith
      refine ⟨Law.mix p hp hq (Law.point m) ν, fun x hx => ?_⟩
      have eq : (Law.mix p hp hq (Law.point m) ν).prob (· ≤ x) =
          p*(if m ≤ x then 1 else 0) + (1-p)*ν.prob (· ≤ x) := by
        simp only [Law.prob, Law.mix, Law.point]
      rw [eq, mul_add, ← mul_assoc, hp', ← mul_assoc, hq']
      rcases hx with hx|rfl
      · have hx' : m ≤ x := hle _ hx
        rw [if_pos hx', hν x (by simp [hx]; tauto)]
        ring
      · have h0 := mul_le_mul_of_nonneg_left (ν.prob_mono (p := (· ≤ x))
          (q := (· ≤ m)) fun _ h => h.trans ham) (sub_nonneg.mpr hm1)
        rw [hν m (.inr rfl)] at h0
        have h1 := mul_nonneg (sub_nonneg.mpr hm1) (ν.prob_nonneg (· ≤ x))
        split <;> linarith
    · refine ⟨Law.point 1, fun x hx => ?_⟩
      rcases hx with hx|rfl
      · exact (ne ⟨x,hx⟩).elim
      · unfold Law.prob
        simp only [Law.avg_point]
        split <;> linarith

variable [Fintype X]

def fraction (v : Score X) (x : X) := (1 + v.val x) / 2

omit [Fintype X] in
theorem fraction_range (v : Score X) (x : X) :
    0 ≤ fraction v x ∧ fraction v x ≤ 1 := by
  have := abs_le.mp (v.property x)
  unfold fraction
  constructor <;> linarith

theorem cut_exists (v : Score X) :
    ∃ μ : Law ℝ, ∀ x, μ.prob (· ≤ fraction v x) = fraction v x := by
  obtain ⟨μ,hμ⟩ := cuts (univ.image (fraction v)) 0 zero_le_one (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact fraction_range _ _)
  refine ⟨μ, fun x => ?_⟩
  simpa using hμ (fraction v x) (.inl (mem_image_of_mem _ (mem_univ x)))

def roundSign (v : Score X) : Law (Hyp X) :=
  (cut_exists v).choose.map fun t =>
    ⟨fun x => sgn (fraction v x - t), sign_sgn _⟩

theorem round_mean (v : Score X) (x : X) :
    (roundSign v).avg (fun h => h.val x) = v.val x := by
  let μ := (cut_exists v).choose
  have eq : μ.prob (· ≤ fraction v x) = fraction v x := (cut_exists v).choose_spec x
  calc
    _ = 2 * μ.prob (· ≤ fraction v x) - 1 := by
      conv_rhs => rhs; rw [← μ.const 1]
      rw [Law.prob, ← μ.scale, ← μ.sub]
      apply μ.congr
      intro t
      simp only [sgn, sub_nonneg]
      split <;> norm_num <;> linarith
    _ = _ := by rw [eq, fraction]; ring

theorem round_risk [Nonempty X] (y : X → ℝ) (v : Score X) :
    (roundSign v).avg (fun h => risk y h.val) = risk y v.val := by
  unfold risk corr
  rw [Law.div, Law.sub, Law.const, ← uniform_comm]
  simp only [Law.scale, round_mean]

def labelWeight (y : Score X) (x : X) (b : Bool) :=
  if b then fraction y x else 1-fraction y x

omit [Fintype X] in
theorem labelWeight_pos (y : Score X) (x : X) (b : Bool) : 0 ≤ labelWeight y x b := by
  cases b
  · exact sub_nonneg.mpr (fraction_range _ _).2
  · exact (fraction_range _ _).1

omit [Fintype X] in
theorem labelWeight_sum (y : Score X) (x : X) : ∑ b, labelWeight y x b = 1 := by
  simp [Fintype.sum_bool, labelWeight]

def signOf (b : Bool) : ℝ := if b then 1 else -1

def labels (y : Score X) : Law (Hyp X) := by
  classical
  exact (Law.products _ (labelWeight_pos y) (labelWeight_sum y)).map
    fun v => ⟨fun x => signOf (v x), fun x => by dsimp [signOf]; split <;> simp⟩

theorem labels_mean (y : Score X) (x : X) :
    (labels y).avg (fun h => h.val x) = y.val x := by
  classical
  unfold labels
  rw [Law.avg_map]
  have h := Law.marginal _ (labelWeight_pos y) (labelWeight_sum y) x signOf
  refine h.trans ?_
  simp [Fintype.sum_bool, labelWeight, signOf, fraction]
  ring

def table (y : Score X) (N : ℕ) [NeZero N] : Law (Score X) :=
  ((labels y).iid N).map fun v =>
    ⟨fun x => (uniform (Fin N)).avg (fun i => (v i).val x),
     fun x => ((uniform (Fin N)).abs_avg _).trans (Law.le _ fun i => (v i).property.bounded x)⟩

theorem table_error [Nonempty X] (y : Score X) (L : ℕ) [NeZero L] :
    (table y (L^2)).avg (fun f => l1 (f.val - y.val)) ≤ 1/(L : ℝ) := by
  unfold l1
  rw [← uniform_comm]
  apply Law.le
  intro x
  let d := fun h : Hyp X => h.val x - y.val x
  have hd : (labels y).avg d = 0 := by
    unfold d; rw [Law.sub, labels_mean, Law.const, sub_self]
  have hv : (labels y).avg (fun h => d h ^ 2) ≤ 1 := by
    have e (h : Hyp X) : d h^2 = 1 - 2*y.val x * h.val x + y.val x^2 := by
      unfold d
      rcases h.property x with he|he <;> rw [he] <;> ring
    simp_rw [e, Law.add, Law.sub, Law.scale, labels_mean, Law.const]
    nlinarith
  let n := L^2
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : (n:ℝ) = (L:ℝ)^2 := by simp [n]
  have hv' : (table y n).avg (fun f => ((f.val-y.val) x)^2) ≤ (1/(L:ℝ))^2 := by
    let u := uniform (Fin n)
    have e (v : Fin n → Hyp X) :
        u.avg (fun i => (v i).val x) - y.val x = (∑ i, d (v i)) / n := by
      calc
        _ = u.avg (fun i => d (v i)) := by simp only [d, Law.sub, Law.const]
        _ = _ := by simp [u, uniform]
    have h := (labels y).avg_square_sum d hd n
    unfold u at e
    simp only [table, Law.avg_map, Pi.sub_apply, e, div_pow, Law.div, h, hn]
    rw [one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ (L:ℝ)^4 by positivity)]
  have h := (table y n).sq_avg (fun f => |(f.val - y.val) x|)
  simp only [sq_abs] at h
  change (table y n).avg _ ≤ _
  exact le_of_sq_le_sq (h.trans hv') (by positivity)

end DNF
