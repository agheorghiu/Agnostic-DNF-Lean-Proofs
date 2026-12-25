import DNF.ModThree
import DNF.Agnostic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Appendix B, final paragraph. The construction in the proof of De et al.,
Theorem 5.9, yields a lower bound on the spectral norm of uniform L¹
approximants. The DNF here enumerates accepting assignments on each block;
the monotone read-once witness and the agnostic results are in `AppendixB`. -/
noncomputable section
open Finset Real
namespace DNF.DETT
open Restriction Circuit
variable {m n d r ℓ : ℕ} {ε : ℝ}

section Padding
variable (e : Fin m ⊕ Fin d ≃ Fin n)

def splitBits : Word n ≃ Word m × Word d :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def active (x : Word n) : Word m := (splitBits e x).1

theorem active_avg (f : Word m → ℝ) :
    (uniform (Word n)).avg (fun x => f (active e x)) = (uniform _).avg f := by
  rw [← uniform_equiv (splitBits e).symm, uniform_prod]
  simp [active, Law.const]

/-- A parity involving an unused bit has zero coefficient. -/
theorem active_hat (f : Word m → ℝ) (s : Word n) :
    (Walsh.cube n).hat (f ∘ active e) s =
      if (Walsh.cube d).dc = (splitBits e s).2 then
        (Walsh.cube m).hat f (active e s) else 0 := by
  have χ (x : Word n) : (Walsh.cube n).χ s x =
      (Walsh.cube m).χ (active e s) (active e x) *
      (Walsh.cube d).χ (splitBits e s).2 (splitBits e x).2 := by
    let g (i) := Walsh.bit.χ (s i) (x i)
    change (∏ i, g i) = _
    rw [← e.prod_comp g, Fintype.prod_sum_type]
    rfl
  have h := (Walsh.cube d).hat_one (splitBits e s).2
  simp only [Walsh.hat, corr, one_mul] at h
  unfold Walsh.hat corr
  rw [← uniform_equiv (splitBits e).symm, uniform_prod]
  simp only [Function.comp_apply, χ, active, Equiv.apply_symm_apply, ← mul_assoc,
    Law.scale, h, Law.mul]
  rw [mul_ite, mul_one, mul_zero]

end Padding

def blocks (r ℓ : ℕ) : Word (r*ℓ) ≃ (Fin r → Word ℓ) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem weight_blocks (x : Word (r*ℓ)) :
    weight x = ∑ i, weight (blocks r ℓ x i) := by
  unfold weight
  rw [← finProdFinEquiv.sum_comp (fun i => (x i).toNat), Fintype.sum_prod_type]
  rfl

variable (e : Fin (r*ℓ) ⊕ Fin d ≃ Fin n)

def formula : Pred n :=
  fun x => ∃ i, weight (blocks r ℓ (active e x) i) % 3 ≠ 0

/-- One conjunction per accepting assignment of a single block. -/
theorem dnf : ∃ C : List (Pattern n), C.length ≤ r*2^ℓ ∧
    ∀ x, formula e x ↔ ∃ T ∈ C, T.holds x := by
  let terms := (univ : Finset (Fin r × Word ℓ)).filter (fun v => weight v.2 % 3 ≠ 0)
  let T (v : Fin r × Word ℓ) : Pattern n :=
    ⟨univ.image (fun j => e (.inl (finProdFinEquiv (v.1,j)))),
      fun k => Sum.elim (fun a => v.2 (finProdFinEquiv.symm a).2) (fun _ => false) (e.symm k)⟩
  have match_iff (v : Fin r × Word ℓ) (x : Word n) :
      (T v).holds x ↔ blocks r ℓ (active e x) v.1 = v.2 := by
    change (T v).holds x ↔ (fun j => x (e (.inl (finProdFinEquiv (v.1,j))))) = v.2
    simp only [Pattern.holds, T, forall_mem_image, mem_univ, true_implies,
      Equiv.symm_apply_apply, Sum.elim_inl, funext_iff]
  refine ⟨terms.toList.map T, ?_, fun x => ?_⟩
  · rw [List.length_map, length_toList]
    simpa [Word, Fintype.card_fun] using card_filter_le
      (univ : Finset (Fin r × Word ℓ)) (fun v => weight v.2 % 3 ≠ 0)
  · simp only [List.mem_map, mem_toList, terms, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i,hi⟩
      let v := (i, blocks r ℓ (active e x) i)
      exact ⟨T v, ⟨v,hi,rfl⟩, (match_iff v x).mpr rfl⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,h⟩
      exact ⟨v.1, by rwa [(match_iff v x).mp h]⟩

theorem size (h : r*2^ℓ ≤ n) : Agnostic.Size n (formula e) := by
  obtain ⟨C,hs,hC⟩ := dnf e
  refine ⟨false,C,hs.trans h,fun x => ?_⟩
  simp [hC, Description.satisfies]

theorem rejection :
    (uniform (Word n)).prob (fun x => ¬formula e x) = prob ℓ 0 ^ r := by
  have h (x : Word n) :
      event (¬formula e x) = ∏ i, hit 0 (blocks r ℓ (active e x) i) := by
    simp [formula, hit, prod_event]
  rw [prob_event]
  simp_rw [h]
  rw [active_avg e (fun x => ∏ i, hit 0 (blocks r ℓ x i)),
    uniform_equiv (blocks r ℓ) (fun x => ∏ i, hit 0 (x i)),
    uniform_pi (fun _ : Fin r => (hit 0 : Word ℓ → ℝ))]
  simp [prob]

/-- On rejection every block weight is divisible by three, so `D` assigns
that input density zero. Independence under `U` gives the exact gap. -/
theorem correlation (hm : 1 ≤ r*ℓ) :
    corr (signed (formula e)) (center ∘ active e) = 2 * prob ℓ 0 ^ r := by
  have h (x : Word n) : signed (formula e) x * center (active e x) =
      center (active e x) + 2 * event (¬formula e x) := by
    by_cases hx : formula e x
    · norm_num [signed, bit, hx]
    have h0 : weight (active e x) % 3 = 0 := by
      rw [weight_blocks, ← Nat.dvd_iff_mod_eq_zero]
      apply dvd_sum
      intro i _
      exact Nat.dvd_iff_mod_eq_zero.mpr (by_contra fun hi => hx ⟨i,hi⟩)
    have hz : center (active e x) = -1 := by simp [center, hit, h0]
    norm_num [signed, bit, hx, hz]
  simp only [corr, Function.comp_apply, h, Law.add, Law.scale, active_avg, center_mean hm,
    zero_add, ← prob_event, rejection]

/-- Transfer to *uniform* approximation. Bounded density controls the
error term; the parity estimate controls the remaining correlation. -/
theorem approximation (hr : 1 ≤ r) (hℓ : 2 ≤ ℓ) (he : 2*ε ≤ (1/4:ℝ)^r)
    (P : Word n → ℝ) (fit : l1 (signed (formula e) - P) ≤ 2*ε) :
    2*ε ≤ 2*(7/8:ℝ)^(r*ℓ) * (Walsh.cube n).mass P := by
  have hm : 1 ≤ r*ℓ := Nat.mul_pos hr (by omega)
  let Z := center ∘ active e
  have good : 4*ε ≤ corr (signed (formula e)) Z := by
    rw [correlation e hm]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (prob_lower hℓ 0) r]
  have low (s : Word n) : |(Walsh.cube n).hat Z s| ≤ 2*(7/8:ℝ)^(r*ℓ) := by
    rw [active_hat]
    split
    · exact small_bias hm _
    · rw [abs_zero]; positivity
  have h := (corr_bound (f := Z) (fun x => center_bounded hm (active e x)) _).trans fit
  rw [corr_sub, corr_comm Z, corr_comm Z] at h
  exact le_trans (by linarith [le_abs_self (corr P Z), (abs_le.mp h).2])
    ((Walsh.cube n).corr_mass low P)

private theorem log_decay : logb 2 (7/8) ≤ -3/16 := by
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num)
    (by norm_num : (7/8:ℝ)^16 ≤ 1/2^3)
  rw [logb_pow, logb_div one_ne_zero (by norm_num), logb_one, logb_pow,
    logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

-- The factor ε in the norm bound costs at most 5r bits. For ℓ ≥ 192
-- the remaining exponent is at least log₂(n) log₂(1/ε) / 64.
private theorem norm_scale (hn : 1 ≤ (n:ℝ)) (he : 0 < ε)
    (hr : 1 ≤ r) (hℓ : 192 ≤ ℓ) (ln : logb 2 n ≤ 2*(ℓ+1 : ℝ))
    (le : -logb 2 ε ≤ 2*(r : ℝ)+3) :
    (7/8:ℝ)^(r*ℓ) * (n:ℝ)^(logb 2 (1/ε)/64) ≤ ε := by
  have npos : 0 < (n:ℝ) := by linarith
  have lpos := logb_nonneg (by norm_num : (1:ℝ) < 2) hn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hℓ' : (192:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h5 : -logb 2 ε ≤ 5*r := by linarith
  apply (logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) he).mp
  rw [logb_mul (by positivity) (by positivity), logb_pow, Nat.cast_mul,
    logb_rpow_eq_mul_logb_of_pos npos, logb_div one_ne_zero he.ne', logb_one]
  linarith only [h5, mul_le_mul_of_nonneg_right h5 lpos,
    mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left hℓ' (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left log_decay (by positivity : 0 ≤ (r:ℝ)*ℓ)]

/-- Choose the paper's two floors by bracketing `n` and `2ε` between
successive powers of `4` and `1/4`, respectively. -/
theorem parameters (a : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ ε : ℝ, (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 →
    ∃ r ℓ : ℕ, 1 ≤ r ∧ 2 ≤ ℓ ∧ r*2^ℓ ≤ n ∧ 2*ε ≤ (1/4:ℝ)^r ∧
      (7/8:ℝ)^(r*ℓ) * (n:ℝ)^(logb 2 (1/ε)/64) ≤ ε := by
  obtain ⟨A,hA⟩ := exists_nat_gt a
  refine ⟨4^(2*A+192),fun n hn ε he hu => ?_⟩
  have hn1 : 1 ≤ n := (one_le_pow₀ (by decide)).trans hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hp : (0:ℝ) < n := by linarith
  have hε := (rpow_pos_of_pos hp (-a)).trans_le he
  obtain ⟨ℓ,hℓ,huℓ⟩ := exists_nat_pow_near hn1 (by decide : 1 < (4:ℕ))
  obtain ⟨r,hlr,hr⟩ := exists_nat_pow_near_of_lt_one
    (by positivity : 0 < 2*ε) (by linarith) (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  have hℓA : 2*A+192 < ℓ+1 :=
    (pow_lt_pow_iff_right₀ (by decide : 1 < (4:ℕ))).mp (hn.trans_lt huℓ)
  have hr1 : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega] at hlr
    norm_num at hlr
    linarith
  have two : logb 2 2 = 1 := logb_self_eq_one (by norm_num)
  have four : logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, logb_pow, two]; norm_num
  have ln := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp
    (by exact_mod_cast huℓ.le : (n:ℝ) ≤ 4^(ℓ+1))
  rw [logb_pow, four, Nat.cast_add, Nat.cast_one, mul_comm] at ln
  have lo := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hlr.le
  have hi := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hr
  rw [logb_pow, logb_div one_ne_zero (by norm_num), logb_one, four, Nat.cast_add,
    Nat.cast_one, logb_mul (by norm_num) hε.ne', two] at lo
  rw [logb_pow, logb_div one_ne_zero (by norm_num), logb_one, four,
    logb_mul (by norm_num) hε.ne', two] at hi
  refine ⟨r,ℓ,hr1,by omega,?_,hr,norm_scale hn' hε hr1 (by omega) ln (by linarith)⟩
  have ha := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (rpow_pos_of_pos hp (-a)) he
  rw [logb_rpow_eq_mul_logb_of_pos hp] at ha
  have hrA : r ≤ 2*A*ℓ := by
    have lpos := logb_nonneg (by norm_num : (1:ℝ) < 2) hn'
    have u : logb 2 n ≤ 4*ℓ := by
      linarith [show (1:ℝ) ≤ ℓ by exact_mod_cast (show 1 ≤ ℓ by omega)]
    have h : (r:ℝ) ≤ 2*A*ℓ := by
      linarith only [hi, ha, mul_le_mul_of_nonneg_right hA.le lpos,
        mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) A)]
    exact_mod_cast h
  have sq (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; nlinarith only [hk,ih]
  have hfit : r ≤ 2^ℓ :=
    hrA.trans ((Nat.mul_le_mul_right ℓ (show 2*A ≤ ℓ by omega)).trans (sq ℓ (by omega)))
  calc
    r*2^ℓ ≤ 2^ℓ*2^ℓ := Nat.mul_le_mul_right _ hfit
    _ = 4^ℓ := by rw [← mul_pow, show (2:ℕ)*2 = 4 by decide]
    _ ≤ n := hℓ

/-- General DNFs in Appendix B. The sign and the list of terms are fixed
before the real approximant is chosen. `dnf` gives the literal patterns. -/
theorem hard_dnf (a : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ ε : ℝ, (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 →
    ∃ (r ℓ d : ℕ) (e : Fin (r*ℓ) ⊕ Fin d ≃ Fin n),
      r*2^ℓ ≤ n ∧ Agnostic.Size n (formula e) ∧
      ∀ P : Word n → ℝ, l1 (signed (formula e) - P) ≤ 2*ε →
        (n:ℝ)^(logb 2 (1/ε)/64) ≤ (Walsh.cube n).mass P := by
  obtain ⟨N,hN⟩ := parameters a
  refine ⟨N,fun n hn ε he hu => ?_⟩
  obtain ⟨r,ℓ,hr,hℓ,hs,hε,scale⟩ := hN n hn ε he hu
  have dim : r*ℓ ≤ n := (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans hs
  let e : Fin (r*ℓ) ⊕ Fin (n-r*ℓ) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp; omega)
  refine ⟨r,ℓ,_,e,hs,size e hs,fun P fit => ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(7/8:ℝ)^(r*ℓ))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left scale (by norm_num)).trans (approximation e hr hℓ hε P fit)

end DNF.DETT
