import DNF.Color

/-! The constant test forces the line algorithm to visit many cells,
regardless of correlations between list entries or between directions. -/
noncomputable section
open Finset
namespace DNF.Obstruction
open Restriction Color
variable {d n b κ : ℕ} {η : ℝ}

def cellMap (h : d ≤ n) : Word n ≃ Word d × Word (n-d) :=
  Fintype.equivOfCardEq (by simp [Word,Fintype.card_fun,← pow_add,Nat.add_sub_of_le h])
def cell (h : d ≤ n) (i : Word d) (x : Word n) := event ((cellMap h x).1 = i)

theorem cell_mean (h : d ≤ n) (i : Word d) :
    (uniform _).avg (cell h i) = 1/2^d := by
  rw [← uniform_equiv (cellMap h).symm,uniform_prod]
  simp only [cell,Equiv.apply_symm_apply,Law.const]
  simp only [uniform,Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun _ _ ne => event_false ne),event_true rfl]
  norm_cast

def accurate (η : ℝ) (f : Word n → ℝ) (l : Line (Word n) κ) :=
  |(uniform _).avg f - (uniform _).avg (l.run f)| ≤ η
def means (η : ℝ) (μ : Law (Line (Word n) κ)) :=
  ∀ f, Bounded f → μ.prob (fun l => ¬accurate η f l) ≤ η

theorem constant_test (Q : (Word n → ℝ) → Prop) (one : Q (fun _ => 1))
    (μ : Law (Line (Word n) κ))
    (ok : ∀ f, Bounded f → μ.prob (fun l => ¬Line.Matches Q η f l) ≤ η) :
    means η μ := by
  intro f hf
  refine le_trans ?_ (ok f hf)
  exact Law.prob_mono _ fun _ bad h => bad (by
    simpa [accurate,corr,Pi.sub_apply,Law.sub] using h _ one)

def visits (l : Line (Word n) κ) := univ.image l.site
def seen (h : d ≤ n) (l : Line (Word n) κ) :=
  (visits l).image fun x => (cellMap h x).1

theorem miss (h : d ≤ n) (small : 4*η*2^d ≤ 1) (pos : 0 < η)
    {μ : Law (Line (Word n) κ)} (ok : means η μ) (i : Word d) :
    μ.prob (fun l => i ∉ seen h l) ≤ 2*η := by
  have v : Bounded (cell h i) := fun _ => (abs_of_nonneg (event_nonneg _)).le.trans (event_le _)
  have z : Bounded (0 : Word n → ℝ) := by intro; simp
  refine le_trans ?_ ((μ.union_le (fun l => ¬accurate η (cell h i) l)
    (fun l => ¬accurate η 0 l)).trans ((add_le_add (ok _ v) (ok _ z)).trans_eq (two_mul _).symm))
  apply Law.prob_mono
  intro l absent
  by_contra! pass
  have e : l.run (cell h i) = l.run 0 := by
    unfold Line.run
    apply congrArg l.eval
    funext j
    exact event_false fun k => absent (mem_image.mpr
      ⟨l.site j,mem_image_of_mem _ (mem_univ j),k⟩)
  unfold accurate at pass
  rw [e,cell_mean,show (uniform _).avg (0 : Word n → ℝ) = 0 from Law.const _ 0] at pass
  have b := (le_div_iff₀ (by positivity : (0:ℝ)<2^d)).mpr small
  linarith [(abs_le.mp pass.1).2,(abs_le.mp pass.2).1]

theorem count_sites (h : d ≤ n) (small : 4*η*2^d ≤ 1) (pos : 0 < η)
    {μ : Law (Line (Word n) κ)} (ok : means η μ) :
    μ.prob (fun l => (visits l).card^2 < 2^d) ≤ 4*η := by
  let missing := fun l : Line (Word n) κ => (uniform (Word d)).avg
    fun i => event (i ∉ seen h l)
  have e : μ.avg missing ≤ 2*η := by
    unfold missing
    rw [← uniform_comm]
    exact Law.le _ (miss h small pos ok)
  have k := μ.markov (f := missing) (fun _ => Law.ge _ fun _ => event_nonneg _) (1/2)
  refine le_trans ?_ (show μ.prob (fun l => 1/2 ≤ missing l) ≤ 4*η by linarith)
  apply Law.prob_mono
  intro l le
  have enough : 2*(seen h l).card ≤ 2^d := by
    have b : (seen h l).card ≤ (visits l).card := card_image_le
    generalize (visits l).card = x at *
    cases x <;> nlinarith
  have eq : missing l = 1 - (seen h l).card/(2:ℝ)^d := by
    change (uniform (Word d)).prob (fun i => ¬ i ∈ seen h l) = _
    rw [Law.prob_not,prob_event]
    congr 1
    have a : ∑ i, event (i ∈ seen h l) = ((seen h l).card:ℝ) := by
      rw [← sum_filter_of_ne (p := fun i => i ∈ seen h l)
        (fun i _ g => by_contra fun u => g (event_false u))]
      rw [filter_mem_eq_inter,univ_inter]
      simp [sum_congr rfl (show ∀ i ∈ seen h l, event (i ∈ seen h l) = 1
        from fun _ hi => event_true hi)]
    simp only [uniform,a,Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
      Nat.cast_ofNat]
  rw [eq]
  have lim : (seen h l).card/(2:ℝ)^d ≤ 1/2 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
      rw [one_mul,mul_comm]; exact_mod_cast enough)
  linarith

def size (c : Paint n b) (i : Fin b) := (univ.filter fun j => c j = i).card
abbrev Lists (c : Paint n b) (κ : ℕ) := ∀ i, Line (Word (size c i)) κ
def full {c : Paint n b} (l : Lists c κ) :=
  Fintype.piFinset (fun i => visits (l i))
def reliable (c : Paint n b) (η : ℝ) (μ : Law (Lists c κ)) :=
  ∀ i, means η (μ.map (fun l => l i))

theorem distinct {c : Paint n b} (l : Lists c κ) :
    (full l).card = ∏ i, (visits (l i)).card := Fintype.card_piFinset _

theorem full_points {c : Paint n b} (l : Lists c κ) (x : ∀ i, Word (size c i)) :
    x ∈ full l ↔ ∃ a : Fin b → Fin κ, ∀ i, (l i).site (a i) = x i := by
  simp only [full,Fintype.mem_piFinset,visits,mem_image,mem_univ,true_and]
  exact ⟨fun h => Classical.axiomOfChoice h,fun ⟨a,ha⟩ i => ⟨a i,ha i⟩⟩

def span (c : Paint n b) (d : ℕ) := ∑ i, min (size c i) d
theorem enough_points (c : Paint n b) (μ : Law (Lists c κ)) (ok : reliable c η μ)
    (small : 4*η*2^d ≤ 1) (pos : 0 < η) :
    μ.prob (fun l => (full l).card^2 < 2^span c d) ≤ 4*b*η := by
  let bad := fun i (l : Lists c κ) => (visits (l i)).card^2 < 2^min (size c i) d
  refine le_trans ?_ ((μ.union_bound bad).trans ?_)
  · apply Law.prob_mono
    intro l h
    by_contra! e
    apply not_le.mpr h
    rw [distinct,span,← Finset.prod_pow_eq_pow_sum,← prod_pow]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => le_of_not_gt (e i)
  · have k (i) : μ.prob (bad i) ≤ 4*η := count_sites (min_le_left _ _)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (min_le_right _ _))
        (by positivity)).trans small) pos (ok i)
    simpa [mul_left_comm,mul_comm,mul_assoc] using
      sum_le_card_nsmul univ (fun i => μ.prob (bad i)) _ (fun i _ => k i)

end DNF.Obstruction
