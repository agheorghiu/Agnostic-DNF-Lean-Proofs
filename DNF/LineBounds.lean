import DNF.Counts

/-! Bounds for the local and parity line procedures, including unsuccessful
tapes. Candidate enumeration contributes to the logarithm of the size
of the validation sample, and does not multiply the number of queries. -/
noncomputable section
open Finset Real
namespace DNF.Cost
open Update Local
variable {n l k t r a b u D : ℕ}

theorem den (l : ℕ) : denom l = 2^(2+l*2) := by
  rw [denom,pow_add,pow_mul]; rfl
theorem step_inv (l : ℕ) : 1/stepSize l = 2^(2+l*2) := by simp [stepSize,den]
theorem tol_inv (l : ℕ) : 1/tol l = 2^l := by simp [tol]
theorem cut_inv (l : ℕ) : 1/cutoff l = 2^(2+l*2+1) := by
  rw [cutoff,one_div_div,pow_succ,← step_inv]; ring
theorem batch_le (k l : ℕ) : batch k l ≤ l := Nat.div_le_self _ _
theorem trial_cap (k l : ℕ) : count k l ≤ 2^(16*l+20) := by
  let t := batch k l
  let v := allowance (stepSize l) (tol l)
  have pv : 0 < v := allow_pos _ (tol_pos _)
  have q : 1/v ≤ 2^(2*(2+l*2)+3+l) := slack (step_pos _) (step_inv l).le (tol_inv l).le
  have kt : (k+1:ℝ)^t ≤ 2^l := by exact_mod_cast batch_bound k l
  have le : (k+1:ℝ)^t/v ≤ 2^(l+(2*(2+l*2)+3+l)) := by
    rw [pow_add,← mul_one_div ((k+1:ℝ)^t)]
    exact mul_le_mul kt q (by positivity) (by positivity)
  have color : (colors k:ℝ)^t ≤ 2^(2*l) := by
    have h : colors k ^ t ≤ 2^(2*l) := by
      rw [colors,mul_pow,← pow_mul,← pow_add]
      exact pow2 (by
        have := Nat.mul_div_le l (Nat.clog 2 (k+1))
        have := batch_le k l
        simp only [t,batch] at *; omega)
    exact_mod_cast h
  let m := l+(2*(2+l*2)+3+l)
  have lg : logCount ((k+1:ℝ)^t/v) ≤ 2^m := (log_cap le).trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
  have inv : 1/chance (colors k) t (cutoff l) ≤ 2^(2+2*l+(2+l*2+1)*2) := by
    rw [chance,show 1/(1/(2*(colors k:ℝ)^t)*(cutoff l^2/2)) =
      4*colors k^t*(1/cutoff l)^2 by simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring,
      pow_add (2:ℝ) (2+2*l),pow_add (2:ℝ) 2,cut_inv,
      pow_mul (2:ℝ) (2+l*2+1),show (2:ℝ)^2 = 4 by norm_num]
    gcongr
  refine grow (more (ceil (a := m+(2+2*l+(2+l*2+1)*2)) ?_)) (by unfold m; omega)
  rw [pow_add,← mul_one_div]
  exact (mul_le_mul_of_nonneg_right lg (by unfold chance; positivity)).trans
    (mul_le_mul_of_nonneg_left inv (by positivity))

theorem lg_pos (h : 1 ≤ k) : 1 ≤ lg k := Nat.clog_pos (by decide) (by omega)
theorem lg_le (k : ℕ) : lg k ≤ k := c2 Nat.lt_two_pow_self
theorem lg_bound (k : ℕ) : k ≤ 2^lg k := (Nat.le_succ _).trans (top _)

theorem books (hk : 1 ≤ k) :
    Fintype.card (Naming.Templates k) ≤ 2^(10*(lg k*k)) := by
  have g := lg_pos hk
  have a := lg_bound k
  have d := more (times a (by decide : 2 ≤ 2^1))
  have z := times (by decide : 3 ≤ 2^2) d
  refine (Naming.count_templates k).trans ?_
  have b := times a (more (power z k))
  exact grow (plus (grow (power d k) (by nlinarith : _ ≤ 9*(lg k*k)))
    (grow b (by nlinarith))) (by nlinarith)

abbrev Pool (n k l : ℕ) := Local.Index (Naming.Templates k) (settings n k l) k
  (batch k l) (count k l) (denom l)
abbrev Sites (n k l : ℕ) := Fin (count k l) × Bucket.Position (settings n k l)

theorem plan_cap (n k l : ℕ) : (settings n k l).l ≤ 6*l+over n+18 := by
  have b := buckets n ((batch_le k l).trans Nat.lt_two_pow_self.le)
    (half_pos (step_pos l)) (cut_inv l).le
  exact b.trans (by omega)

theorem sites_cap (n k l : ℕ) : Fintype.card (Sites n k l) ≤ 2^(24*l+2*over n+44) := by
  rw [Bucket.queries]
  exact grow (times (trial_cap k l) (times
    (shifts n ((batch_le k l).trans Nat.lt_two_pow_self.le) _) (pow2 (plan_cap n k l))))
    (by omega)

theorem unions (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) :
    l*(k/batch k l) ≤ 2*(lg k*k) := by
  have g := lg_pos hk
  have t : 1 ≤ batch k l := Nat.div_pos (c2 hl) g
  have h : l ≤ 2*lg k*batch k l := by
    have q : l < (batch k l+1)*lg k := (Nat.div_lt_iff_lt_mul g).mp (Nat.lt_succ_self _)
    nlinarith
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [mul_assoc (2*lg k),mul_assoc 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)))

theorem pool_cap (n : ℕ) (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) :
    Fintype.card (Pool n k l) ≤ 2^(128*(lg k*k)+32*l+16*dim n+64) := by
  rw [candidate_count]
  have g := lg_pos hk
  have jl := Nat.div_le_self k (batch k l)
  have le := unions hk hl
  have abs := absorb n (k/batch k l) (lg k) (jl.trans (lg_bound k))
  have A := times (trial_cap k l) (pow2 (plan_cap n k l))
  have B := power (more A) (k/batch k l)
  have cap : (16*l+20+(6*l+over n+18)+1)*(k/batch k l) ≤ 90*(lg k*k)+8*dim n := by
    nlinarith [Nat.le_mul_of_pos_left k g,Nat.mul_le_mul_left (lg k) jl]
  have wire : 2+k ≤ 2^(lg k+1) := by
    rw [pow_succ]; have : k+1 ≤ 2^lg k := top _; omega
  have e := times (grow B cap) (times A (times (books hk) (power wire k)))
  have d := times (by decide : 2 ≤ 2^1) (den l).le
  have cuts := plus d (pow2 (show 1 ≤ 1+(2+l*2) by omega))
  have v : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  exact grow (plus (grow cuts (by omega : _ ≤ 128*(lg k*k)+32*l+16*dim n+63))
    (grow e (by nlinarith))) (by omega)

theorem line (n : ℕ) (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) :
    (Reduction.line n k l).κ ≤ 2^(32*l+2*over n+64) := by
  have g : lg k ≤ l := c2 hl
  have m := pool_cap n hk hl
  have s : 1+(128*(lg k*k)+32*l+16*dim n+64)+(2*(2+l*2)+3+l) ≤ 2^(2*l+over n+10) := by
    have h := (Nat.le_succ k).trans hl
    have a := grow (times (g.trans Nat.lt_two_pow_self.le) h) (show l+l ≤ 2*l+over n by omega)
    have b := grow (Nat.lt_two_pow_self (n := l)).le (show l ≤ 2*l+over n by omega)
    have c := grow (show dim n ≤ 2^over n from top _) (show over n ≤ 2*l+over n by omega)
    have := Nat.one_le_pow (2*l+over n) 2 (by decide)
    rw [pow_add _ _ 10]; omega
  exact grow (length (step_pos _) (step_inv l).le (tol_pos _) (tol_inv l).le
    m (sites_cap n k l) s) (by omega)

theorem parity (n t : ℕ) {η : ℝ} (he : 0 < η) (ht : t ≤ 2^l) (hi : 1/η ≤ 2^l) :
    let P := Bucket.plan n t (η/2)
    let r := Bucket.repetitions (η/2) (allowance (η/2) η)
    Search.length (Parity.Addresses P r) (Parity.Candidates P r) (η/2) η ≤
      2^(16*l+2*over n+48) := by
  have h : 1/(η/2) ≤ 2^(l+1) := by
    rw [one_div_div,pow_succ,← mul_one_div]; linarith
  have z := repeats (half_pos he) h (slack (half_pos he) h hi)
  have r := z.trans Nat.lt_two_pow_self.le
  have B := pow2 (buckets n ht (half_pos he) h)
  let P := Bucket.plan n t (η/2)
  let R := Bucket.repetitions (η/2) (allowance (η/2) η)
  have a : Fintype.card (Parity.Candidates P R) ≤ 2^(9*l+over n+22) := by
    simp only [Parity.Candidates,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
      Restriction.Word,Fintype.card_fun,Fintype.card_bool]
    exact grow (more (times r B)) (by omega)
  have b : Fintype.card (Parity.Addresses P R) ≤ 2^(11*l+2*over n+27) := by
    rw [Bucket.queries]
    exact grow (times r (times (shifts n ht _) B)) (by omega)
  exact grow (length (half_pos he) h he hi a b Nat.lt_two_pow_self.le) (by omega)

end DNF.Cost
