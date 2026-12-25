import DNF.Trials
import DNF.Library
import DNF.Calibration
import DNF.PaddedGrid

/-! A nonadaptive line program for any finite library of tests on formal
variables. Query cost depends on the logarithm of the number of templates.
The failure event includes both matching and calibration. -/
noncomputable section
open Finset
namespace DNF.Local
open Restriction Description Bucket Update
variable {n b t k r B l : ℕ} {C : Type} {η θ : ℝ}

abbrev Index (C : Type) (P : Plan n) (k t r B : ℕ) :=
  Cuts B ⊕ Options C (Fin r × Word P.l) k t
variable [NeZero b]
def search (book : Book C k) (P : Plan n) (b t r B : ℕ) [NeZero b] :
    Search (Word n) (Fin r → Trial P b) (Fin r × Position P) (Index C P k t r B) where
  draw := uniform _
  site := sites P
  list u v y := Sum.elim (cut v.val) (candidate book (entry P u y))

theorem uniform_search (book : Book C k) (P : Plan n) : (search book P b t r B).Uniform := by
  rintro ⟨i,j⟩ g
  exact (uniform_coord i (fun u : Trial P b => g (point P u j))).trans (uniform_point P j g)

theorem integral (book : Book C k) (P : Plan n) :
    Integral (search book P b t r B) := by
  intro u v y i
  cases i with
  | inl i => exact int_cut _ _
  | inr i =>
    intro x
    simp only [search,Sum.elim_inr,candidate]
    generalize book _ _ = a
    cases a
    · exact ⟨0,by simp⟩
    · simp only [event_true, mul_one]
      exact int_sign ((Walsh.cube n).sign _) _

omit [NeZero b] in
def Goal (book : Book C k) (B : ℕ) (η : ℝ) (h v : Word n → ℝ) :=
  Match (Encoded book) η h v ∧ ∀ i : Cuts B, |corr (h-v) (cut v i).val| ≤ η

theorem successful (book : Book C k) (P : Plan n) [NeZero B]
    (hs : Sized P t θ) (ht : 0 < t) (hθ : 0 < θ) (hb : 2*k ≤ b) (he : 0 < η)
    (loss : (k+1:ℝ)^t*(2*θ^2) ≤ (η/2/2)^2) (gain : (k+1:ℝ)^t*(1/B) ≤ η/2/2)
    {h : Word n → ℝ} (hh : Bounded h) :
    (search book P b t (tries b k t θ (allowance (1/B) η)) B).Success h
      (fun v => Goal book B η h v.val) (1/B) (allowance (1/B) η) := by
  let γ : ℝ := 1/B
  let ξ := allowance γ η
  let r := tries b k t θ ξ
  let A := search book P b t r B
  have hx : 0 < ξ := allow_pos _ he
  have hg : 0 < γ := div_pos one_pos (Nat.cast_pos.mpr (NeZero.pos _))
  intro v bad
  by_cases hc : ∀ i : Cuts B, |corr (h-v.val) (cut v.val i).val| ≤ η
  · obtain ⟨q,hq,heavy⟩ := violation (fun hm => bad ⟨hm,hc⟩ :
      ¬Match (Encoded book) η h v.val)
    obtain ⟨bq,T,hsz,dep⟩ := domain hq
    refine le_trans ?_ (listed_all P hs hθ hx (bounded hh v) hb hsz)
    apply Law.prob_mono
    intro u miss cov
    obtain ⟨I,R,z,hp,hi,hr,ok⟩ := recover ht hsz cov (by positivity) dep bq
      (by positivity) hg.le loss gain heavy
    obtain ⟨j,hj⟩ := candidate_exists (entry P u (residual h v ∘ sites P u)) hq hp hi hr z
    exact miss ⟨.inr j,hj.symm ▸ ok⟩
  · push_neg at hc
    obtain ⟨i,hi⟩ := hc
    have hγ : γ ≤ η/2 := by
      have le : 1 ≤ (k+1:ℝ)^t := one_le_pow₀ (by simp)
      exact (le_mul_of_one_le_left hg.le le).trans (gain.trans (by linarith))
    have h1 : γ ≤ |corr (residual h v) (cut v.val i).val| := by
      apply hγ.trans
      simp only [corr,residual,div_mul_eq_mul_div,Law.div,abs_div]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right hi.le (by norm_num)
    refine le_trans ?_ hx.le
    rw [prob_event]
    exact Law.le _ fun u => (event_false (not_not.mpr ⟨.inl i,h1⟩)).le

def denom (l : ℕ) := 4*(2^l)^2
instance (l : ℕ) : NeZero (denom l) := ⟨by unfold denom; positivity⟩
def tol (l : ℕ) := (1:ℝ)/2^l
def stepSize (l : ℕ) := (1:ℝ)/denom l
def cutoff (l : ℕ) := stepSize l/2
def batch (k l : ℕ) := l / Nat.clog 2 (k+1)
def colors (k : ℕ) := 2 * 2^(Nat.clog 2 (k+1))
instance (k : ℕ) : NeZero (colors k) := ⟨by unfold colors; positivity⟩
def count (k l : ℕ) := tries (colors k) k (batch k l) (cutoff l)
  (allowance (stepSize l) (tol l))

theorem step_pos (l : ℕ) : 0 < stepSize l := by unfold stepSize denom; positivity
theorem tol_pos (l : ℕ) : 0 < tol l := by unfold tol; positivity
theorem batch_bound (k l : ℕ) : (k+1)^batch k l ≤ 2^l := by
  refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)

theorem params (k l : ℕ) :
    (k+1:ℝ)^batch k l*(2*cutoff l^2) ≤ (tol l/2/2)^2 ∧
    (k+1:ℝ)^batch k l*stepSize l ≤ tol l/2/2 := by
  have h : (k+1:ℝ)^batch k l ≤ (2:ℝ)^l := by exact_mod_cast batch_bound k l
  have hs : stepSize l = tol l^2/4 := by simp [stepSize,denom,tol,div_pow]; ring
  have he : 0 < tol l := tol_pos _
  have le : tol l ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have g : (k+1:ℝ)^batch k l*stepSize l ≤ tol l/2/2 := by
    refine (mul_le_mul_of_nonneg_right h (step_pos l).le).trans_eq ?_
    rw [hs,tol]; field_simp; ring
  refine ⟨?_,g⟩
  unfold cutoff
  have h1 := mul_le_mul_of_nonneg_right g (step_pos l).le
  have h2 : stepSize l ≤ tol l/2 := by rw [hs]; nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 he.le]

def settings (n k l : ℕ) := plan n (batch k l) (cutoff l)
def engine (book : Book C k) (n l : ℕ) :=
  search book (settings n k l) (colors k) (batch k l) (count k l) (denom l)

theorem succeeds (book : Book C k) (hk : 1 ≤ k) (hl : k+1 ≤ 2^l)
    {h : Word n → ℝ} (hh : Bounded h) :
    (engine book n l).Success h (fun v => Goal book (denom l) (tol l) h v.val)
      (stepSize l) (allowance (stepSize l) (tol l)) := by
  have ht : 0 < cutoff l := half_pos (step_pos _)
  have ht' : 0 < batch k l :=
    Nat.div_pos ((Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp hl)
      (Nat.clog_pos (by decide) (by omega))
  have hc : 2*k ≤ colors k := Nat.mul_le_mul_left _
    ((Nat.le_succ k).trans (Nat.le_pow_clog (by decide) _))
  exact successful book _ (plan_sized _ _ ht) ht' ht hc (tol_pos l)
    (params k l).1 (params k l).2 hh

variable [Fintype C] [Numbered C]
def line (book : Book C k) (n l : ℕ) := (engine book n l).solve (stepSize l) (tol l)

theorem marginal (book : Book C k) : UniformList (line book n l) :=
  (engine book n l).marginal (uniform_search _ _)

theorem joint (book : Book C k) (hk : 1 ≤ k) (hl : k+1 ≤ 2^l)
    {h : Word n → ℝ} (hh : Bounded h) :
    (line book n l).prob (fun a => ¬(Line.Matches (Encoded book) (tol l) h a ∧
      Line.Calibrated (tol l) h a)) ≤ tol l := by
  refine le_trans ?_ ((engine book n l).solves hh (Goal book (denom l) (tol l) h)
    (succeeds book hk hl hh) (step_pos l) (tol_pos l))
  simp only [line,Search.solve,Search.program,prob_event,Law.avg_map]
  apply Law.mono
  intro tape
  by_cases hg : Goal book (denom l) (tol l) h
      (((engine book n l).compile (stepSize l) tape).run h)
  · have gv : Grid (denom l) (((engine book n l).compile (stepSize l) tape).run h) :=
      line_grid _ (integral _ _) _ _
    have cal := calibrate (Line.bounded _ hh) gv hg.2
    rw [event_false (not_not.mpr ⟨hg.1,cal⟩)]
    exact event_nonneg _
  · rw [event_true hg]; exact event_le _

theorem matching (book : Book C k) (hk : 1 ≤ k) (hl : k+1 ≤ 2^l)
    {Q : (Word n → ℝ) → Prop} (enc : ∀ q, Q q → Encoded book q) :
    Matches (line book n l) Q (tol l) := by
  intro h hh
  refine le_trans ?_ (joint book hk hl hh)
  exact Law.prob_mono _ fun _ bad ok => bad (fun q hq => ok.1 q (enc q hq))

theorem calibrated (book : Book C k) (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) :
    Calibrates (line book n l) (tol l) := by
  intro h hh
  refine le_trans ?_ (joint book hk hl hh)
  exact Law.prob_mono _ fun _ bad ok => bad ok.2

omit [Numbered C] in
theorem candidate_count (P : Plan n) :
    Fintype.card (Index C P k t r B) = (2*B+2) +
      (r*2^P.l+1)^(k/t)*(r*2^P.l*(Fintype.card C*(2+k)^k)) := by
  simp [Index,Cuts,Options,Wire,Word,Fintype.card_fun,Nat.add_assoc]

end DNF.Local
