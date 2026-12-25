import DNF.LineBounds

/-! From one line to a grid and to the complete batches of queries.
`dim n` is O(log(2+n)) and `conf δ` is O(log log(4/δ)). -/
noncomputable section
open Finset
namespace DNF.Cost
open Description Params
variable {n k l b u m D j : ℕ} {ε δ a : ℝ}

def conf (δ : ℝ) := lg (Params.bits (1/δ))
def queries (n b u : ℕ) (D : ℕ) := (Reduction.machine n (lengthBound D u) u).queries b
def cap (n k u : ℕ) := Fintype.card (Pool n k (3*u+1))
def charge (b u k : ℕ) := b*u + k*Nat.clog 2 (2*k)

theorem accumulate (h : m ≤ 2^(96*u+2*over n+96)) (hu : 1 ≤ u) (hb : b ≤ 2^u) :
    m^b ≤ 2^(200*(b*u)+16*dim n) := by
  refine grow (power h b) ?_
  nlinarith [absorb n b u hb]

theorem grid_for (n : ℕ) (hk : 1 ≤ k) (hl : k+1 ≤ 2^(3*u+1)) (hu : 1 ≤ u) (hb : b ≤ 2^u) :
    (Reduction.machine n k u).queries b ≤ 2^(200*(b*u)+16*dim n) := by
  apply accumulate _ hu hb
  exact grow (line n hk hl) (by omega)

theorem candidates_for (n : ℕ) (hk : 1 ≤ k) (hl : k+1 ≤ 2^(3*u+1)) (hu : 1 ≤ u) (hb : 1 ≤ b) :
    cap n k u ≤ 2^(200*charge b u k+16*dim n) := by
  have h : lg k ≤ Nat.clog 2 (2*k) := Nat.clog_mono_right _ (by omega)
  refine grow (pool_cap n hk hl) ?_
  unfold charge
  have := Nat.mul_le_mul_right k h
  have a := Nat.le_mul_of_pos_left u hb
  nlinarith

theorem grid (n : ℕ) (hd : 2 ≤ D) (hu : 64*D ≤ u) (hb : b ≤ 2^u) :
    queries n b u D ≤ 2^(200*(b*u)+16*dim n) := by
  obtain ⟨hk,hl⟩ := Reduction.lengths hd hu
  exact grid_for n (by omega : 1 ≤ lengthBound D u) hl (by omega) hb

theorem candidates (n : ℕ) (hd : 2 ≤ D) (hu : 64*D ≤ u) (hb : 1 ≤ b) :
    cap n (lengthBound D u) u ≤ 2^(200*charge b u (lengthBound D u)+16*dim n) := by
  obtain ⟨hk,hl⟩ := Reduction.lengths hd hu
  exact candidates_for n (by omega : 1 ≤ lengthBound D u) hl (by omega) hb

theorem fast_grid (n : ℕ) (hu : 1 ≤ u) (hb : b ≤ 2^u) :
    (Threshold.parity n u).queries b ≤ 2^(200*(b*u)+16*dim n) := by
  apply accumulate _ hu hb
  exact grow (parity n u (Local.tol_pos u) Nat.lt_two_pow_self.le (tol_inv u).le) (by omega)

theorem validation_trials (hp : 0 < a) (ha : 1/a ≤ 2^u) (_hd : 0 < δ) :
    Params.repeats a δ ≤ 2^(conf δ+u+1) := by
  have l : 2/δ ≤ (2:ℝ)^(Params.bits (1/δ)+1) := by
    rw [pow_succ,← mul_one_div]; linarith [show 1/δ ≤ (2:ℝ)^Params.bits (1/δ) from bits_le.mp le_rfl]
  have x : Update.logCount (2/δ) ≤ 2^conf δ := (log_cap l).trans
    (by exact_mod_cast (show Params.bits (1/δ)+1 ≤ 2^conf δ from top _))
  apply more
  apply ceil
  rw [pow_add,← mul_one_div]
  exact (mul_le_mul_of_nonneg_right x (by positivity)).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))

theorem validation_size (hp : 0 < a) (ha : 1/a ≤ 2^u) (hd : 0 < δ) (hj : 0 < j)
    (hc : j ≤ 2^(conf δ+u+6)) :
    validation a δ j ≤ 2^(conf δ+3*u+20) := by
  let r := Params.bits (1/δ)
  have x : 1/(δ/2) ≤ (2:ℝ)^(r+1) := by
    rw [one_div_div,pow_succ,← mul_one_div]
    linarith [show 1/δ ≤ (2:ℝ)^r from bits_le.mp le_rfl]
  have k : 1/(2*a) ≤ (2:ℝ)^u := (one_div_le_one_div_of_le hp (by linarith : a ≤ 2*a)).trans ha
  have h := checks_limit (by positivity) k (by positivity) x hj hc
  have l : 1+(conf δ+u+6)+(r+1) ≤ 2^(conf δ+u+5) := by
    have a := grow (Nat.lt_two_pow_self (n := conf δ)).le (Nat.le_add_right _ u)
    have b := grow (Nat.lt_two_pow_self (n := u)).le (Nat.le_add_left _ (conf δ))
    have c := grow (show r+1 ≤ 2^conf δ from top _) (Nat.le_add_right _ u)
    rw [pow_add _ _ 5]; omega
  exact h.trans (grow (more (times l (le_refl _))) (by omega))

def agnosticBatch (ε δ : ℝ) (q : ℕ) :=
  Agnostic.trials ε δ * (Agnostic.scale ε ^ 2 * q * Agnostic.scale ε ^ 2) +
    validation (ε/2) δ (Agnostic.trials ε δ)

def marginBatch (ε δ : ℝ) (q : ℕ) :=
  Threshold.trials δ * q + validation ε δ (Threshold.trials δ)

theorem agnostic_batch (he : 0 < ε) (hd : 0 < δ) (hp : 1 ≤ b) (hu : 1 ≤ u)
    (ha : Agnostic.scale ε ≤ 2^u) (hq : m ≤ 2^(200*(b*u)+16*dim n)) :
    agnosticBatch ε δ m ≤ 2^(240*(b*u)+16*dim n+conf δ) := by
  have e : 16/ε ≤ (2:ℝ)^u := (round _).trans (by exact_mod_cast ha)
  have a : 1/(ε/2/5) ≤ (2:ℝ)^u := by
    rw [one_div_div,div_div_eq_mul_div]
    have k := div_le_div_of_nonneg_right (by norm_num : (5:ℝ)*2 ≤ 16) he.le
    exact k.trans e
  have v : 1/(ε/2) ≤ (2:ℝ)^u := by
    rw [one_div_div]
    exact (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 16) he.le).trans e
  have c : Agnostic.trials ε δ ≤ 2^(conf δ+u+1) := validation_trials (by positivity) a hd
  have z := validation_size (by positivity) v hd (NeZero.pos (Agnostic.trials ε δ))
    (grow c (by omega))
  have h := times c (times (times (power ha 2) hq) (power ha 2))
  have := Nat.le_mul_of_pos_left u hp
  exact grow (plus (grow h (by omega : _ ≤ 239*(b*u)+16*dim n+conf δ))
    (grow z (by omega))) (by omega)

theorem margin_batch (he : 0 < ε) (hd : 0 < δ) (hp : 1 ≤ b) (hu : 1 ≤ u)
    (ha : 1/ε ≤ 2^u) (hq : m ≤ 2^(200*(b*u)+16*dim n)) :
    marginBatch ε δ m ≤ 2^(240*(b*u)+16*dim n+conf δ) := by
  have h : Threshold.trials δ ≤ 2^(conf δ+1+1) := validation_trials
    (by norm_num : (0:ℝ)<3/4) (by norm_num) hd
  have z := validation_size he ha hd (NeZero.pos (Threshold.trials δ)) (grow h (by omega))
  have := Nat.le_mul_of_pos_left u hp
  exact grow (plus (grow (times h hq) (by omega : _ ≤ 239*(b*u)+16*dim n+conf δ))
    (grow z (by omega))) (by omega)

/-- The extra factor due to the ambient dimension and confidence
is a fixed polynomial, independent of the number of directions. -/
theorem polynomial (n E : ℕ) (δ : ℝ) :
    2^(E+16*dim n+conf δ) ≤
      2^E*(8*(n+2))^16*(2*(Params.bits (1/δ)+2)) := by
  rw [pow_add,pow_add,mul_comm 16,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (expand n) _))
    (back (Params.bits (1/δ)+1))

end DNF.Cost
