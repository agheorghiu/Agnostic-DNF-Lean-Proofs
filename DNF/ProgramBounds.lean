import DNF.TraversalBounds

/-! Budgets for the public schedules and for the coin input of the
executable learners. `Program.visits` is the full-scan schedule; the
coin count is the actual width of `Learner.prepare`'s input. -/
namespace DNF.Run
open Cost Traversal RandomBits
variable {n b m k u R J N L B D : ℕ} {e : Engine}

theorem local_room [NeZero b] (n : ℕ) (δ : ℝ) (hk : 1 ≤ k) (hl : k+1 ≤ 2^(3*u+1))
    (hu : 1 ≤ u) (hb : b ≤ 2^u) :
    Room n b (Reduction.padding u) k (Arithmetic.bound n (charge b u k) δ)
      (Schedule.localLine n k (3*u+1)) := by
  let E := charge b u k
  let R := Arithmetic.bound n E δ
  have a : b*u ≤ E := Nat.le_add_right _ _
  have v : u ≤ b*u := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  have l : lg k*k ≤ E := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (show k+1 ≤ 2*k by omega))).trans
      (Nat.le_add_left _ _)
  have c : k ≤ E := (Nat.le_mul_of_pos_left k (lg_pos hk)).trans l
  have p := Arithmetic.local_grid_for n δ hk hl hu hb
  obtain ⟨hn,ha⟩ := Arithmetic.room n E δ
  have y : Reduction.padding u^2 ≤ R := grow (power (le_refl (2^(3*u+1))) 2) (by omega)
  have w : 2^k ≤ R := pow2 (by omega)
  refine ⟨hn,ha,Nat.lt_two_pow_self.le.trans w,w,?_,?_,?_,?_,?_,grow hb (by omega),y⟩
  · rw [Schedule.templates_eq]
    exact grow (books hk) (by omega)
  · rw [Schedule.local_candidates]
    exact grow (candidates_for n hk hl hu (NeZero.pos b)) (by change 200*E+_ ≤ _; omega)
  · rw [Schedule.local_length]
    exact (Nat.le_self_pow (NeZero.ne b) _).trans p.size
  · rw [Schedule.local_length]; exact p.positive
  · rw [Schedule.local_length]; exact p.size

theorem parity_room [NeZero b] (n : ℕ) (δ : ℝ) (hu : 1 ≤ u) (hb : b ≤ 2^u) :
    Room n b (2^u) 0 (Arithmetic.bound n (b*u) δ) (Schedule.parityLine n u u) := by
  let R := Arithmetic.bound n (b*u) δ
  have v := Nat.le_mul_of_pos_left u (NeZero.pos b)
  have p := Arithmetic.fast_grid n δ hu hb
  obtain ⟨hn,ha⟩ := Arithmetic.room n (b*u) δ
  have r : 4 ≤ R := Fact.out
  have x : (Schedule.parityLine n u u).length ≤ R := by
    rw [Schedule.parity_length]
    exact (Nat.le_self_pow (NeZero.ne b) _).trans p.size
  have y : 1 ≤ (Schedule.parityLine n u u).length := by
    rw [Schedule.parity_length]; exact p.positive
  refine ⟨hn,ha,Nat.zero_le _,by change 1 ≤ R; omega,by change 1 ≤ R; omega,?_,x,y,?_,
    grow hb (by omega),grow (power (le_refl _) 2) (by omega)⟩
  · let a := Schedule.parityLine n u u
    have h0 : 1 ≤ a.sample := Nat.succ_pos _
    have h1 : 1 ≤ a.stages := Nat.succ_pos _
    have h2 : 1 ≤ a.shiftCount := Nat.succ_pos _
    have h3 : a.repetitions * 2^a.bucketBits ≤
        a.repetitions * (a.shiftCount*2^a.bucketBits) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2)
    change a.repetitions * 2^a.bucketBits + 1 ≤ R
    exact (Nat.add_le_add h3 h0).trans ((Nat.le_mul_of_pos_left _ h1).trans x)
  · rw [Schedule.parity_length]; exact p.size

namespace Program

def Space (n R : ℕ) : Program → Prop
  | .one e b m _ _ => Room n b m e.slots R (e.plan n)
  | .several e b m L B _ _ =>
    Room n b m e.slots R (e.plan n) ∧ L^2 ≤ R ∧ 2*(L*(B*m^2)) ≤ R
  | .short .. => n ≤ R

structure Budget (n R : ℕ) (p : Program) : Prop where
  coins : (p.execute n).coins ≤ Arithmetic.Plan.bits n R
  scans : p.visits n ≤ R^49
  space : p.Space n R

theorem Budget.allowance {p : Program} {E : ℕ} {δ : ℝ}
    (h : Budget n (Arithmetic.bound n E δ) p) :
    (p.execute n).coins + p.visits n ≤ Cost.allowance n E δ := by
  let t := 240*E+16*dim n+conf δ
  have a : (p.execute n).coins ≤ 2^(6*t+12) :=
    h.1.trans (bits_size (le_refl _) (Arithmetic.room n E δ).1)
  have b : p.visits n ≤ 2^(t*49) := h.2.trans_eq (pow_mul _ _ _).symm
  exact (grow (plus (grow a (show _ ≤ 512*t+63 by omega)) (grow b (by omega)))
    (by change _ ≤ 512*t+64; omega)).trans (envelope n E δ)

section
variable [hr : Fact (4 ≤ R)]
  (h : Room n b m e.slots R (e.plan n))
include h

omit hr in
theorem grid_limit :
    Fintype.card (Grid (e.lines n).run b m) ≤ 2^gridBudget n R := by
  have w := (e.length n).symm.le.trans h.length
  exact grid_bits _ ((e.bits n).trans (Nat.mul_le_mul w
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right h.slots 4)))) h.directions h.padding

theorem one_bound [NeZero b] [NeZero J] (q : J*(e.plan n).length^b+N ≤ R) :
    Budget n R (.one e b m J N) := by
  have p : 0 < (e.plan n).length^b := one_le_pow₀ h.positive
  have j := (Nat.le_mul_of_pos_right J p).trans ((Nat.le_add_right _ _).trans q)
  constructor
  · rw [execute,single,positive_eq,positive_eq]
    have hr' := hr.out
    exact seed_bits (grow (grid_limit h) (grid_le n (by omega))) j ((Nat.le_add_left _ _).trans q)
  · exact grids_bound h (G := 1) (K := 1) (by simpa using q)
  · exact h

theorem several_bound [NeZero b] [NeZero m] [NeZero L] [NeZero B] [NeZero J]
    (d : 2*(L*(B*m^2)) ≤ R) (q : J*(L^2*(e.plan n).length^b*L^2)+N ≤ R) :
    Budget n R (.several e b m L B J N) := by
  have p : 0 < (e.plan n).length^b := one_le_pow₀ h.positive
  have a := (Nat.le_add_right _ _).trans q
  have t := pow_pos (NeZero.pos L) 2
  have j := (Nat.le_mul_of_pos_right J (Nat.mul_pos (Nat.mul_pos t p) t)).trans a
  have l : L^2 ≤ R := (Nat.le_mul_of_pos_left _ (Nat.mul_pos t p)).trans
    ((Nat.le_mul_of_pos_left _ (NeZero.pos J)).trans a)
  constructor
  · rw [execute,multi,positive_eq,positive_eq,positive_eq,positive_eq,positive_eq]
    exact seed_bits (sequence_bits _ (grid_limit h) l d) j ((Nat.le_add_left _ _).trans q)
  · exact grids_bound h q
  · exact ⟨h,l,d⟩
end

end Program
end DNF.Run
