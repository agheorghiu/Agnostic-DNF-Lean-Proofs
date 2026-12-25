import DNF.Composition

/-! Truncated tail summation for the number of leaves, and for the
weighted Fourier estimate after the final restriction. -/
noncomputable section
open Finset Real
namespace DNF.Switch
variable {n m a t : ℕ} {C : Family n m} {p : Rate}

theorem tail (hm : 1 ≤ m) (ht : 1 ≤ t) (ha : m ≤ 2^(a+1))
    (small : 512*p.val*t ≤ 1) (width : Width C t) (j : ℕ) :
    (p.coin n).prob (fun r => j < depth C a r) ≤ (m:ℝ)*(1/8:ℝ)^j := by
  refine (switching p.lo p.hi hm ht ha width j).trans ?_
  have := p.lo
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

private theorem trunc {z : ℝ} (hz : 1 ≤ z) (d k n : ℕ) (hd : d ≤ k+n) :
    z^d ≤ z^k + (z-1)*∑ j ∈ range n, z^(k+j)*event (k+j < d) := by
  induction n generalizing d with
  | zero =>
    simpa using pow_le_pow_right₀ hz hd
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : d ≤ k+n
    · rw [event_false (not_lt.mpr h),mul_zero,add_zero]
      exact ih d h
    · have lt : k+n < d := not_le.mp h
      have h1 := ih (k+n) le_rfl
      have he (j : ℕ) (hj : j ∈ range n) :
          z^(k+j)*event (k+j < d) = z^(k+j)*event (k+j < k+n) := by
        have := mem_range.mp hj
        rw [event_true (by omega : k+j < d),event_true (by omega : k+j < k+n)]
      rw [sum_congr rfl he,event_true lt,mul_one,show d = k+n+1 by omega,pow_succ]
      linarith

theorem moment {z : ℝ} (hz : 1 ≤ z) (hu : z < 8) (k : ℕ)
    (h : ∀ j, (p.coin n).prob (fun r => j < depth C a r) ≤ (m:ℝ)*(1/8:ℝ)^j) :
    (p.coin n).avg (fun r => z ^ depth C a r) ≤
      z^k + (z-1) * (m*(z/8)^k*(1/(1-z/8))) := by
  have h0 : 0 ≤ z := by linarith
  have b (r) : depth C a r ≤ k+n := (depth_le (all_ready C a r)).trans (by omega)
  refine ((p.coin n).mono (fun r => trunc hz _ _ _ (b r))).trans ?_
  rw [Law.add, Law.const, Law.scale, Law.sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  calc
    _ ≤ ∑ j ∈ range n, m*(z/8)^k*(z/8)^j := by
      apply sum_le_sum
      intro j _
      rw [Law.scale, ← prob_event]
      refine (mul_le_mul_of_nonneg_left (h (k+j)) (by positivity : 0 ≤ z^(k+j))).trans_eq ?_
      rw [mul_assoc (m:ℝ),← pow_add,show z/8 = z*(1/8) by ring,mul_pow]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by linarith)]
      linarith [geom_sum_mul (z/8) n,pow_nonneg (by positivity : 0 ≤ z/8) n]

theorem log_bound (m : ℕ) : m ≤ 2^(residualDepth m + 1) := by
  have : 2*m ≤ 2^residualDepth m := Nat.le_pow_clog (by decide) _
  rw [pow_succ]; omega

theorem leaves (hm : 1 ≤ m) (ht : 1 ≤ t) (small : 512*p.val*t ≤ 1) (width : Width C t) :
    (p.coin n).avg (fun r => (2:ℝ) ^ depth C (residualDepth m) r) ≤ 1+4*m := by
  refine (moment (by norm_num : (1:ℝ) ≤ 2) (by norm_num) 0
    (tail hm ht (log_bound m) small width)).trans ?_
  rw [pow_zero,pow_zero]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem final_cost (ht : 1 ≤ t) (small : 512*p.val*t ≤ 1)
    {F : Formula n} (width : ∀ T ∈ F, T.vars.card ≤ t) :
    (p.coin n).avg (fun r => (5:ℝ) ^ (depth (fun _ : Fin 1 => F) 1 r + 1)) ≤ 60 := by
  simp_rw [pow_succ,Law.mul]
  have h := moment (by norm_num : (1:ℝ) ≤ 5) (by norm_num) 0
    (tail (C := fun _ : Fin 1 => F) (a := 1) le_rfl ht (by decide) small (fun _ => width))
  norm_num at h
  linarith

theorem path_cost (hm : 1 ≤ m) (ht : 1 ≤ t) (small : 512*p.val*t ≤ 1)
    (width : Width C t) {q : ℝ} (hq : 0 ≤ q) (endSmall : 512*q*residualDepth m ≤ 1) :
    (p.coin n).avg (fun r => (1+4*q) ^ depth C (residualDepth m) r) ≤ 2 := by
  let k := residualDepth m
  have hk : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  change 512*q*k ≤ 1 at endSmall
  have q0 : q ≤ 1/512 := by nlinarith
  let z := 1+4*q
  have hz : 1 ≤ z := by unfold z; linarith
  have hu : z ≤ 2 := by unfold z; linarith
  refine (moment hz (by linarith) k (tail hm ht (log_bound m) small width)).trans ?_
  have a : z^k ≤ 4/3 := by
    have e : z ≤ exp (4*q) := by unfold z; rw [add_comm]; exact add_one_le_exp _
    refine (pow_le_pow_left₀ (by linarith) e k).trans ?_
    rw [← exp_nat_mul]
    refine (exp_le_exp.mpr (by linarith : (k:ℝ)*(4*q) ≤ 1/4)).trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have b : (m:ℝ)*(z/8)^k ≤ 1 := by
    have h1 : (m:ℝ) ≤ 2^k := by
      exact_mod_cast (show m ≤ 2^k from (by omega : m ≤ 2*m).trans
        (Nat.le_pow_clog (by decide) _))
    refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith : 0 ≤ z/8) k)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by linarith) (by linarith)
  have h2 : 0 < 1-z/8 := by linarith
  have c : (m:ℝ)*(z/8)^k*(1/(1-z/8)) ≤ 2 :=
    (mul_le_of_le_one_left (by positivity) b).trans ((div_le_iff₀ h2).mpr (by linarith))
  have h3 : z-1 ≤ 1/128 := by unfold z; linarith
  linarith [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hz)]

end DNF.Switch
