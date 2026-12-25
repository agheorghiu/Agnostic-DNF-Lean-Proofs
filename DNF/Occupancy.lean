import DNF.Cells

/-! Count distinct points without grouping the blocks. Until half the
capacity is occupied at least half the colors increase the truncated
sum. The expected waiting time to fill `M` positions is at most `2 M`. -/
noncomputable section
open Finset
namespace DNF.Obstruction
open Color
variable {n b d M : ℕ}

def push (i : Fin b) (c : Paint n b) : Paint (n+1) b :=
  Fin.cons i c

theorem span_push (i : Fin b) (c : Paint n b) (d : ℕ) :
    span (push i c) d = span c d + if size c i < d then 1 else 0 := by
  have h (j : Fin b) : size (push i c) j = (if i=j then 1 else 0) + size c j := by
    simp only [size,card_filter,Fin.sum_univ_succ,push,Fin.cons_zero,Fin.cons_succ]
  have e (j : Fin b) : min (size (push i c) j) d =
      min (size c j) d + if i=j then (if size c i < d then 1 else 0) else 0 := by
    rw [h]
    by_cases k : i=j
    · subst j; split_ifs <;> omega
    · simp [k]
  simp only [span,e,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

def deficit (d M : ℕ) (c : Paint n b) := 2*span c d < b*d ∧ span c d < M
def filled (d M : ℕ) (c : Paint n b) : ℝ := (min (span c d) M : ℕ)

variable [NeZero b]
theorem step_gain (c : Paint n b) (d M : ℕ) :
    filled d M c + event (deficit d M c)/2 ≤
    (uniform (Fin b)).avg fun i => filled d M (push i c) := by
  by_cases h : deficit d M c
  · have e (i : Fin b) : filled d M (push i c) = filled d M c +
        (if size c i < d then 1 else 0 : ℝ) := by
      have := h.2
      unfold filled
      rw [span_push]
      split_ifs <;> norm_cast
      omega
    simp_rw [e,Law.add,Law.const,event_true h]
    apply add_le_add le_rfl
    simp only [uniform,Fintype.card_fin,sum_boole]
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (NeZero.pos b)),one_mul]
    have hi : (univ.filter (fun i => ¬size c i < d)).card*d ≤ span c d := by
      rw [← Nat.nsmul_eq_mul,← sum_const,sum_filter]
      exact sum_le_sum fun i _ => by split <;> omega
    have eq := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => size c i < d)
    rw [card_univ,Fintype.card_fin] at eq
    have le : b ≤ (univ.filter (fun i => size c i < d)).card*2 := by
      by_contra! bad
      nlinarith [h.1,congrArg (· * d) eq]
    exact_mod_cast le
  · rw [event_false h,zero_div,add_zero]
    exact Law.ge _ fun i => by unfold filled; rw [span_push]; gcongr; omega

theorem push_uniform (f : Paint (n+1) b → ℝ) :
    (uniform _).avg f =
      (uniform (Paint n b)).avg (fun c => (uniform _).avg fun i => f (push i c)) := by
  rw [← uniform_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)),uniform_prod,uniform_comm]
  rfl

theorem occupancy (n d M : ℕ) :
    n*(uniform (Paint n b)).prob (deficit d M) ≤
      2*(uniform (Paint n b)).avg (filled d M) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by norm_num) (Law.ge _ fun _ => Nat.cast_nonneg _)
  | succ n ih =>
    have p : (uniform (Paint (n+1) b)).prob (deficit d M) ≤
        (uniform (Paint n b)).prob (deficit d M) := by
      rw [prob_event,prob_event,push_uniform]
      apply Law.mono
      intro c
      apply Law.le
      intro i
      by_cases h : deficit d M (push i c)
      · have k : deficit d M c := by
          unfold deficit at *
          rw [span_push] at h
          omega
        rw [event_true h,event_true k]
      · rw [event_false h]; exact event_nonneg _
    have a := (uniform (Paint n b)).mono (fun c => step_gain c d M)
    rw [Law.add,Law.div,← prob_event,← push_uniform (filled d M)] at a
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg n)]

theorem shortage (hn : 1 ≤ n) (d M : ℕ) :
    (uniform (Paint n b)).prob (deficit d M) ≤ 2*M/n := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (occupancy n d M).trans (mul_le_mul_of_nonneg_left
    (Law.le _ fun _ => Nat.cast_le.mpr (min_le_right _ _)) (by norm_num))

end DNF.Obstruction
