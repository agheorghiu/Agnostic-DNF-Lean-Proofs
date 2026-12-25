import DNF.Precision
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Appendix A: convert the finite obstruction into a statement for
every sufficiently large dimension. All logs in this file are base two. -/
noncomputable section
open Finset Real Filter Topology
namespace DNF.Obstruction
open Tribes
variable {n b κ t m w r k : ℕ} {a c : ℝ}

abbrev Coord (t m w r : ℕ) := ((Fin t × Fin m) × Fin w) ⊕ Fin r
def value (x : Input t m w r) : Coord t m w r → Bool :=
  Sum.elim (fun i => x.1 i.1.1 i.1.2 i.2) x.2

/-- A bounded junta times any parity, including parity on the unused bits. -/
def Test (k : ℕ) (f : Input t m w r → ℝ) :=
  ∃ (T : Finset (Coord t m w r)) (q : Input t m w r → ℝ) (s : Input t m w r),
    T.card ≤ k ∧ Bounded q ∧
    (∀ x y, (∀ i ∈ T, value x i = value y i) → q x = q y) ∧
    ∀ x, f x = (basis t m w r).χ s x * q x

theorem test_allowed (f : Input t m w r → ℝ) (h : Test k f) : allowed k f := by
  obtain ⟨T,q,s,sz,bq,dep,eq⟩ := h
  let A := T.image fun i => Sum.elim (fun j => some j.1.2) (fun _ => none) i
  let B := univ.filter (fun i : Fin m => some i ∈ A)
  have hb : B.card ≤ k := by
    have h : B.image some ⊆ A := by
      rintro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hi).2
    rw [← card_image_of_injective B (f := some) (fun _ _ => Option.some.inj)]
    exact (card_le_card h).trans (card_image_le.trans sz)
  refine ⟨fun _ => B,s.1,fun x => (Walsh.cube r).χ s.2 x.2 * q x,?_,fun _ => hb,?_,?_⟩
  · intro x; rw [abs_mul,Walsh.unit,one_mul]; exact bq _
  · intro x y u
    apply congrArg ((Walsh.cube r).χ s.2 u * ·)
    apply dep
    rintro (⟨⟨i,j⟩,l⟩|i) hi
    · have h : j ∈ B := mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
      simp [value,mix,blend,h]
    · rfl
  · intro x
    rw [eq]
    change ((∏ i, (chars m w).χ (s.1 i) (x.1 i)) * _)*_ = _
    ring

def failure (a : ℝ) (n : ℕ) :=
  2*(n:ℝ)^(-a) + 2*(logb 2 n)^2/n

theorem vanishes (ha : 0 < a) : Tendsto (failure a) atTop (𝓝 0) := by
  have p := ((tendsto_rpow_neg_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  have u := ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2/log 2^2)
  have e := p.add u
  simp only [Function.comp_def,mul_zero,add_zero,one_mul] at e
  refine e.congr' (Eventually.of_forall fun n => ?_)
  simp only [failure,logb,div_pow]; ring

theorem parameters (ha : 0 < a) :
    ∃ H : ℝ, 0 < H ∧ ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n ∧ 2 ≤ logb 2 n ∧
    ∃ t m w : ℕ, 1 ≤ t ∧ 8*t ≤ w ∧ 4*m = 2^w ∧ t*m*w ≤ n ∧
      (t:ℝ) ≤ logb 2 n ∧ logb 2 n ≤ H*t ∧ (n:ℝ)^(-a) ≤ (1/2:ℝ)^(12*t) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (12/a+12)
  have h1 : 12 ≤ l := by
    have k : (12:ℝ) ≤ l := by linarith [show 0 ≤ 12/a by positivity]
    exact_mod_cast k
  refine ⟨2*l,by positivity,2^l,fun n hn => ?_⟩
  have nn : 1 ≤ n := (one_le_pow₀ (by decide)).trans hn
  obtain ⟨t,ht,hu⟩ := exists_nat_pow_near nn (by
    exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : l ≠ 0))
  have t1 : 1 ≤ t := by
    by_contra! h
    rw [show t=0 by omega] at hu
    simp at hu
    omega
  rw [← pow_mul] at ht hu
  have hlog := logb_self_eq_one (by norm_num : (1:ℝ)<2)
  have lo := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0 < (2:ℝ)^(l*t))
    (show (2:ℝ)^(l*t) ≤ n by exact_mod_cast ht)
  have hi := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ) < n)
    (show (n:ℝ) ≤ 2^(l*(t+1)) by exact_mod_cast hu.le)
  simp only [logb_pow,hlog,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at lo hi
  have lr : (12:ℝ) ≤ l := by exact_mod_cast h1
  have tr : (1:ℝ) ≤ t := by exact_mod_cast t1
  have ll : 12*(t:ℝ) ≤ logb 2 n := by nlinarith
  refine ⟨nn,by linarith,t,2^(8*t),8*t+2,t1,by omega,?_,?_,by linarith,?_,?_⟩
  · rw [pow_add]; ring
  · have hs : t*(8*t+2) ≤ 2^(4*t) := by
      clear ht hu lo hi ll tr
      induction t, t1 using Nat.le_induction with
      | base => decide
      | succ t h ih =>
        rw [Nat.mul_succ 4,pow_add]; nlinarith
    rw [mul_right_comm]
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4*t+8*t ≤ l*t by nlinarith)).trans ht
  · nlinarith
  · apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [logb_rpow_eq_mul_logb_of_pos (by positivity),logb_pow,logb_div one_ne_zero (by norm_num),
      logb_one,hlog,Nat.cast_mul,Nat.cast_ofNat]
    have k : 12/a ≤ l := by linarith
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp k) (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left lo ha.le]

theorem complexity_le (hc : 0 < c) (L : ℝ) (hl : 2 ≤ L) (hk : (k:ℝ) ≤ L^c) :
    (complexity k:ℝ) ≤ (c+4)*logb 2 L := by
  have h := logb_self_eq_one (by norm_num : (1:ℝ)<2)
  have hu : 1 ≤ logb 2 L := h.ge.trans
    (logb_le_logb_of_le (by norm_num) (by norm_num) hl)
  have ll : 1 ≤ L^c := one_le_rpow (by linarith) hc.le
  have a : (1:ℝ)+2*k ≤ 2^2*L^c := by linarith
  by_cases z : k = 0
  · subst k
    have e : complexity 0 = 1 := by simp [complexity]
    rw [e,Nat.cast_one]; nlinarith
  let p := Nat.clog 2 (1+2*k)
  have hp : 1 ≤ p := Nat.clog_pos (by decide) (by omega)
  have e : (2:ℝ)^(p-1) ≤ 1+2*k := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2)
      (show 1 < 1+2*k by omega)).le
  have q := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) (e.trans a)
  rw [logb_pow,h,Nat.cast_sub hp,Nat.cast_one,logb_mul (by norm_num) (by positivity),
    logb_pow,h,logb_rpow_eq_mul_logb_of_pos (by linarith)] at q
  change ((p+1:ℕ):ℝ) ≤ _
  push_cast at *
  linarith

def exponent (H c : ℝ) := 1/(8*(c+4)*H^2)

theorem convert_count {H : ℝ} (hh : 0 < H) (hc : 0 < c) (hn : 1 ≤ n)
    (hl : 2 ≤ logb 2 n) (ht : logb 2 n ≤ H*t) (hk : (k:ℝ) ≤ (logb 2 n)^c)
    (p N : ℕ) (hp : t*t ≤ p*(4*complexity k)) (h : 2^p ≤ N^2) :
    (n:ℝ)^(exponent H c * logb 2 n / logb 2 (logb 2 n)) ≤ N := by
  have nn : 0 < N := Nat.pos_of_ne_zero (by intro he; simp [he] at h)
  have np : (0:ℝ) < n := by positivity
  have hn' : (0:ℝ) < N := by positivity
  have lg := logb_pos (by norm_num : (1:ℝ)<2) (show 1 < logb 2 n by linarith)
  have q := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0 < (2:ℝ)^p)
    (show (2:ℝ)^p ≤ (N:ℝ)^2 by exact_mod_cast h)
  rw [logb_pow,logb_pow,logb_self_eq_one (by norm_num),mul_one,Nat.cast_ofNat] at q
  have h1 : (t:ℝ)*t ≤ p*(4*(complexity k:ℝ)) := by exact_mod_cast hp
  have h2 := complexity_le hc _ hl hk
  have u := mul_le_mul q (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) ((Nat.cast_nonneg _).trans q)
  have e := mul_le_mul_of_nonneg_left (h1.trans u) (sq_nonneg H)
  apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) hn').mp
  rw [logb_rpow_eq_mul_logb_of_pos np,exponent]
  simp only [div_mul_eq_mul_div,div_div,one_mul]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (by linarith) ht 2]

end DNF.Obstruction
