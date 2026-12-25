import DNF.Tribes
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Explicit constants for the lower bound. Using a smaller width (about
`log n / 4`) avoids asymptotic rounding conventions. The `r` remaining bits
make the dimension exactly `n`. -/
noncomputable section
open Finset Real
namespace DNF

variable {X : Type} [Fintype X] [Nonempty X]

theorem abs_loss (y c : X → ℝ) (hy : Sign y) (hc : Sign c) :
    l1 (y - c) = 1 - corr y c := by
  have e (x : X) : |(y - c) x| = 1 - y x * c x := by
    rcases hy x with h|h <;> rcases hc x with k|k <;> norm_num [h,k]
  simp only [l1, e, Law.sub, Law.const, corr]

theorem regression_corr {y c f : X → ℝ} {ε : ℝ} (hy : Sign y) (hc : Sign c)
    (h : 4*ε ≤ corr c y) (fit : l1 (y-f) ≤ l1 (y-c) + 2*ε) :
    2*ε ≤ corr f y ∧ l1 f ≤ 2 - 2*ε := by
  rw [abs_loss _ _ hy hc, corr_comm] at fit
  have hl : 1 - corr f y ≤ l1 (y-f) := by
    unfold l1 corr
    conv_lhs => lhs; rw [← (uniform X).const 1]
    rw [← Law.sub]
    apply Law.mono
    intro x
    simp only [Pi.sub_apply]
    rcases hy x with hx|hx
    · simpa [hx] using le_abs_self (1 - f x)
    · rw [hx]
      linarith [neg_le_abs (-1 - f x)]
  have hu : l1 f ≤ 1 + l1 (y-f) := by
    unfold l1
    conv_rhs => lhs; rw [← (uniform X).const 1]
    rw [← Law.add]
    apply Law.mono
    intro x
    simp only [Pi.sub_apply]
    have := abs_sub_le (f x) (y x) 0
    rw [abs_sub_comm (f x) (y x), sub_zero, sub_zero] at this
    linarith [hy.bounded x]
  constructor <;> linarith

theorem approximation_fit (y c f : X → ℝ) {e : ℝ} (h : l1 (c-f) ≤ e) :
    l1 (y-f) ≤ l1 (y-c) + e := by
  refine le_trans ?_ (add_le_add le_rfl h)
  unfold l1
  rw [← Law.add]
  exact Law.mono _ fun x => abs_sub_le (y x) (c x) (f x)

namespace Walsh
variable [DecidableEq X] (W : Walsh X)

def supp (f : X → ℝ) := univ.filter (fun s => W.hat f s ≠ 0)

theorem mass_le_card {f : X → ℝ} (h : l1 f ≤ 2) :
    W.mass f ≤ 2 * (W.supp f).card := by
  unfold mass
  rw [← sum_filter_of_ne (p := fun s => W.hat f s ≠ 0)
    (fun s _ hs hz => hs (by simp [hz]))]
  simpa [supp, mul_comm] using sum_le_card_nsmul (W.supp f) (fun s => |W.hat f s|)
    2 (fun s _ => (W.hat_bound f s).trans h)

theorem support_lower {y c : X → ℝ} {ε τ L : ℝ} (he : 0 < ε)
    (hy : Sign y) (hc : Sign c) (h : 4*ε ≤ corr c y)
    (ht : 0 < τ) (low : ∀ s, |W.hat y s| ≤ τ) (hL : τ * L ≤ ε)
    (f : X → ℝ) (fit : l1 (y-f) ≤ l1 (y-c) + 2*ε) :
    2 * L ≤ W.mass f ∧ L ≤ (W.supp f).card := by
  obtain ⟨hr,hf⟩ := regression_corr hy hc h fit
  have hm : 2*L ≤ W.mass f := by
    apply le_of_mul_le_mul_left _ ht
    linarith [W.corr_mass low f, le_abs_self (corr f y)]
  exact ⟨hm, by linarith [W.mass_le_card (f := f) (by linarith)]⟩

/-- A small squared Fourier tail would give an accurate sparse approximation. -/
theorem project (f : X → ℝ) (S : Finset X) {e : ℝ} (he : 0 ≤ e)
    (ht : ∑ s ∈ Sᶜ, W.hat f s ^ 2 ≤ e^2) :
    ∃ g, W.supp g ⊆ S ∧ l1 (f-g) ≤ e := by
  let g := fun x => ∑ s ∈ S, W.hat f s * W.χ s x
  have hg (t : X) : W.hat g t = if t ∈ S then W.hat f t else 0 := by
    calc
      _ = ∑ s ∈ S, W.hat f s * corr (W.χ s) (W.χ t) := by
        simp only [hat, corr, g, sum_mul, mul_assoc, Law.sum, Law.scale]
      _ = _ := by simp [W.orth]
  refine ⟨g, ?_, ?_⟩
  · intro t ht
    by_contra hn
    simp [supp, hg, hn] at ht
  have hsq := (uniform X).sq_avg (fun x => |(f-g) x|)
  simp only [sq_abs, ← W.energy] at hsq
  have ha (s : X) : W.hat (f-g) s = W.hat f s - W.hat g s := by
    simp only [hat, corr, Pi.sub_apply, sub_mul, Law.sub]
  have heq : ∑ s, W.hat (f-g) s ^ 2 = ∑ s ∈ Sᶜ, W.hat f s ^ 2 := by
    rw [← sum_add_sum_compl S (fun s => W.hat (f-g) s ^ 2)]
    rw [sum_eq_zero (fun s hs => by simp [ha, hg, hs]), zero_add]
    exact sum_congr rfl fun s hs => by simp [ha, hg, mem_compl.mp hs]
  rw [heq] at hsq
  unfold l1
  nlinarith
end Walsh

namespace Tribes
private theorem log_two : logb 2 2 = 1 := logb_self_eq_one (by norm_num)
private theorem log_four : logb 2 4 = 2 := by
  rw [show (4:ℝ)=2^2 by norm_num, logb_pow, log_two]; norm_num
private theorem log_sixteen : logb 2 16 = 4 := by
  rw [show (16:ℝ)=2^4 by norm_num, logb_pow, log_two]; norm_num

private theorem square_pow (w : ℕ) (hw : 4 ≤ w) : w*w ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    rw [pow_succ]
    nlinarith

theorem parameters (a : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ ε : ℝ, (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 →
    ∃ w t : ℕ, 1 ≤ w ∧ t * 2^w * w ≤ n ∧
      4 * ε ≤ (1/2:ℝ)^t ∧
      (2 * p w)^t * (n:ℝ)^(logb 2 (1/ε) / 64) ≤ ε := by
  obtain ⟨A,hA⟩ := exists_nat_gt a
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8*A : ℕ) (by decide : 1 < (2:ℕ))
  refine ⟨16^(k+8), fun n hn ε he hu => ?_⟩
  have hn1 : 1 ≤ n := le_trans (one_le_pow₀ (by decide)) hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hε := lt_of_lt_of_le (rpow_pos_of_pos hn' (-a)) he
  obtain ⟨w,hw,hwn⟩ := exists_nat_pow_near hn1 (by decide : 1 < (16:ℕ))
  have hkw : k+8 < w+1 := (pow_lt_pow_iff_right₀ (by decide : 1 < (16:ℕ))).mp
    (hn.trans_lt hwn)
  obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < 4*ε by positivity) (by linarith)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have ht1 : 1 ≤ t := by
    by_contra! hh
    have : t=0 := by omega
    rw [this] at ht
    norm_num at ht
    linarith
  have hw8 : (8:ℝ) ≤ w := by exact_mod_cast (show 8 ≤ w by omega)
  have ht1' : (1:ℝ) ≤ t := by exact_mod_cast ht1
  have ln := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hn'
    (show (n:ℝ) ≤ (16:ℝ)^(w+1) by exact_mod_cast hwn.le)
  rw [logb_pow, log_sixteen, Nat.cast_add, Nat.cast_one] at ln
  have lo := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0 < 4*ε by positivity) ht'
  have hi := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0 < (1/2:ℝ)^(t+1) by positivity) ht.le
  rw [logb_mul (by norm_num) hε.ne', log_four, logb_pow, logb_div one_ne_zero
    (by norm_num), logb_one, log_two] at lo
  rw [logb_mul (by norm_num) hε.ne', log_four, logb_pow, logb_div one_ne_zero
    (by norm_num), logb_one, log_two, Nat.cast_add, Nat.cast_one] at hi
  refine ⟨w,t,by omega,?_,ht',?_⟩
  · have haε := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (rpow_pos_of_pos hn' (-a)) he
    rw [logb_rpow_eq_mul_logb_of_pos hn'] at haε
    have htu : t ≤ 8*A*w := by
      have hn0 := logb_nonneg (by norm_num : (1:ℝ)<2)
        (show (1:ℝ) ≤ n by exact_mod_cast hn1)
      have : (t:ℝ) ≤ 8*A*w := by
        nlinarith [mul_le_mul_of_nonneg_right hA.le hn0,
          mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α := ℝ) A)]
      exact_mod_cast this
    calc
      t * 2^w * w ≤ (8*A*w) * 2^w * w := by gcongr
      _ = (8*A)*(w*w)*2^w := by ring
      _ ≤ (2^w)*(2^w)*2^w := by
        have h8 : 8*A ≤ 2^w := hk.le.trans (pow_le_pow_right₀ (by decide) (by omega))
        have hs := square_pow w (by omega)
        gcongr
      _ ≤ 16^w := by rw [← mul_pow, ← mul_pow]; gcongr; decide
      _ ≤ n := hw
  · have hp : 0 < p w := by unfold p; positivity
    apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) hε).mp
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_mul (by norm_num) hp.ne',
      logb_rpow_eq_mul_logb_of_pos hn', logb_div one_ne_zero hε.ne', logb_one,
      p, logb_div one_ne_zero (by positivity), logb_one, logb_pow, log_two]
    have h0 := logb_nonneg (by norm_num : (1:ℝ)<2)
      (show (1:ℝ) ≤ n by exact_mod_cast hn1)
    have h1 : -logb 2 ε ≤ 4*t := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    have h3 := mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α := ℝ) t)
    nlinarith [mul_le_mul_of_nonneg_right hw8 (Nat.cast_nonneg (α := ℝ) t)]

/-- Proposition B.1, with `1/64` in the exponent. `accepts` gives the explicit
monotone read-once formula, and `dimension` identifies its input size. -/
theorem global_fourier (a : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ ε : ℝ, (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 →
    ∃ t m w r : ℕ, t*m*w+r = n ∧ t*m ≤ n ∧ 1 ≤ w ∧
    ∀ f : Input t m w r → ℝ,
      (l1 (comparator - f) ≤ 2*ε ∨
       l1 (labels-f) ≤ l1 ((labels : Input t m w r → ℝ)-comparator) + 2*ε) →
      2 * (n:ℝ)^(logb 2 (1/ε) / 64) ≤ (basis t m w r).mass f ∧
      (n:ℝ)^(logb 2 (1/ε) / 64) ≤ ((basis t m w r).supp f).card := by
  obtain ⟨N,hN⟩ := parameters a
  refine ⟨N+1, fun n hn ε he hu => ?_⟩
  obtain ⟨w,t,hw,hsize,ht,hl⟩ := hN n (by omega) ε he hu
  obtain ⟨m,hm,hq,hq',hbal⟩ := balance hw
  have hdim : t*m*w ≤ n := le_trans (by gcongr) hsize
  let r := n-t*m*w
  refine ⟨t,m,w,r,by unfold r; omega,
    le_trans (Nat.le_mul_of_pos_right _ hw) hdim,hw,fun f hf => ?_⟩
  have he' : 0 < ε := lt_of_lt_of_le
    (rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-a)) he
  have hcorr : 4*ε ≤ corr (comparator : Input t m w r → ℝ) labels := by
    rw [labels_corr]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hq t,
      pow_le_pow_left₀ (by linarith : 0 ≤ 2*q w m - 1)
        (by linarith : 2*q w m - 1 ≤ q w m) t]
  apply (basis t m w r).support_lower he' labels_sign comparator_sign hcorr
    (by unfold p; positivity) (labels_hat hbal) hl
  exact hf.elim (approximation_fit labels comparator f) id

end Tribes
end DNF
