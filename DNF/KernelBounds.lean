import DNF.Plans
import DNF.Minimum

/-! Explicit circuit budgets. The exponent for `bound` is the same as
for the array bounds; the circuit has a fixed power of that size. -/
noncomputable section
namespace DNF.Arithmetic
open Restriction Update Cost Oracle Color
variable {n b m l k t D R u E : ℕ} {δ : ℝ}

def bound (n E : ℕ) (δ : ℝ) := 2^(240*E+16*dim n+conf δ)
instance (n E : ℕ) (δ : ℝ) : Fact (4 ≤ bound n E δ) := by
  have : 1 ≤ dim n := Nat.succ_pos _
  exact ⟨grow (by decide : 4 ≤ 2^2) (by omega)⟩

theorem room (n E : ℕ) (δ : ℝ) :
    n ≤ bound n E δ ∧ Bucket.bits n ≤ bound n E δ := by
  have a : n ≤ 2^dim n := (show n ≤ 2+n by omega).trans
    (grow (top (2+n)) (Nat.le_succ _))
  have b : Bucket.bits n ≤ 2^dim n := grow Nat.lt_two_pow_self.le (Nat.le_succ _)
  exact ⟨grow a (by omega),grow b (by omega)⟩

theorem solve {U P I : Type} [Fintype P] [Fintype I] [Nonempty I] [Fact (4 ≤ R)]
    [Numbered I] [Numbered P]
    {A : Search (Word n) U P I} {γ η : ℝ} (h : Lists R A)
    {B : ℕ} [NeZero B] (integer : Local.Integral A) (hb : B ≤ R) (stepSize : γ = 1/B)
    (hi : Fintype.card I ≤ R) (hw : Search.length P I γ η ≤ R) :
    (A.solve γ η).Supports (Kernel R) := by
  intro f g eq
  simp only [Search.solve,Search.program,Law.avg_map]
  exact Law.congr _ fun t => eq _ (line_kernel h hi (by unfold checks; omega) integer hb stepSize
    t hw (Nat.succ_pos _))

theorem length_pos (P I : Type) [Fintype P] [Fintype I] (γ η : ℝ) :
    1 ≤ Search.length P I γ η := by
  rw [Search.length,Search.width_eq]
  exact Nat.one_le_iff_ne_zero.mpr (by unfold checks rounds; positivity)

theorem local_line (n : ℕ) {R : ℕ} [Fact (4 ≤ R)] (hn : n ≤ R)
    (ha : Bucket.bits n ≤ R) (hp : 2^(6*l+over n+18) ≤ R) (hk : 2^k ≤ R)
    (hc : Fintype.card (Pool n k l) ≤ R) (hw : (Reduction.line n k l).κ ≤ R) :
    (Reduction.line n k l).tape.Supports (Kernel R) := by
  have h : 2*Local.denom l ≤ R := by
    rw [den,← pow_succ']
    exact (pow2 (by omega : 2+l*2+1 ≤ 6*l+over n+18)).trans hp
  exact solve (A := Local.engine (Naming.all n k) n l) (γ := Local.stepSize l) (η := Local.tol l)
    (local_lists _ _ hn ha ((pow2 (plan_cap n k l)).trans hp) hk h)
    (Local.integral _ _) (show Local.denom l ≤ R by omega) rfl hc hw

theorem parity_comm (n t : ℕ) : (Threshold.parity n t).tape.Commutable := by
  unfold Threshold.parity Parity.line Search.solve Search.program
  apply Law.Commutable.map
  apply Law.iid_comm
  unfold Search.sample
  apply Law.Commutable.bind
  · apply Law.finite_comm
  intro _
  apply Law.Commutable.map
  apply Law.finite_comm

theorem parity_line (n t : ℕ) {R : ℕ} [Fact (4 ≤ R)] (hn : n ≤ R)
    (ha : Bucket.bits n ≤ R) (hp : 2^(9*l+over n+22) ≤ R)
    {η : ℝ} (he : 0 < η) (ht : t ≤ 2^l) (hi : 1/η ≤ 2^l)
    {B : ℕ} [NeZero B] (stepSize : η/2 = 1/B)
    (hw : 2^(16*l+2*over n+48) ≤ R) :
    (Parity.line n t η).Supports (Kernel R) := by
  have h : 1/(η/2) ≤ 2^(l+1) := by
    rw [one_div_div,pow_succ,← mul_one_div]; linarith
  have r := (Cost.repeats (half_pos he) h (slack (half_pos he) h hi)).trans
    Nat.lt_two_pow_self.le
  have z := pow2 (buckets n ht (half_pos he) h)
  have e : B ≤ 2^(l+1) := by
    rw [stepSize,one_div_one_div] at h
    exact_mod_cast h
  refine solve (A := Parity.engine n t η) (γ := η/2) (η := η)
    (parity_lists _ hn ha (le_trans (grow z (by omega)) hp))
    (fun _ _ _ _ => Local.int_sign ((Walsh.cube n).sign _))
    ((grow e (by omega)).trans hp) stepSize ?_
    ((Cost.parity n t he ht hi).trans hw)
  simp only [Parity.Candidates,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Word,Fintype.card_fun,Fintype.card_bool]
  exact (grow (more (times r z)) (by omega)).trans hp

structure Ready (A : Algorithm n) (b m R : ℕ) [NeZero b] [NeZero m] : Prop where
  comm : A.tape.Commutable
  positive : 1 ≤ A.κ
  size : A.queries b ≤ R
  cost : (tapes A.tape b m).Supports (GridCost A.tape b m R)
  coins : Dyadic b → (tapes A.tape b m).Coins (RandomBits.gridBudget n R)

variable [NeZero b]

theorem local_grid_for (n : ℕ) (δ : ℝ) (bk : 1 ≤ k) (hl : k+1 ≤ 2^(3*u+1))
    (hu : 1 ≤ u) (hb : b ≤ 2^u) :
    Ready (Reduction.machine n k u) b (Reduction.padding u) (bound n (charge b u k) δ) := by
  let E := charge b u k
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have a : b*u ≤ E := Nat.le_add_right _ _
  have v : u ≤ b*u := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  have c : k ≤ E := (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide : 1 < 2)
    (by omega : 1 < 2*k))).trans (Nat.le_add_left _ _)
  have q : (Reduction.machine n k u).queries b ≤ bound n E δ :=
    grow (grid_for n bk hl hu hb) (by omega)
  have p : 1 ≤ (Reduction.machine n k u).κ := length_pos _ _ _ _
  have x : (Reduction.machine n k u).κ ≤ bound n E δ := grow (line n bk hl) (by omega)
  have y : Reduction.padding u^2 ≤ bound n E δ :=
    grow (power (le_refl (2^(3*u+1))) 2) (by omega)
  change Ready (Reduction.machine n k u) b (Reduction.padding u) (bound n E δ)
  refine ⟨line_comm _ _ _,p,q,grid_cost _ ?_ p (grow hb (by omega)) q y,?_⟩
  · obtain ⟨hn,ha⟩ := room n E δ
    exact local_line n hn ha (pow2 (by omega : 6*(3*u+1)+over n+18 ≤ 240*E+16*dim n+conf δ))
      (pow2 (by omega)) (grow (candidates_for n bk hl hu (NeZero.pos b)) (by change 200*E+_ ≤ _; omega))
      x
  · intro two
    have r : k ≤ bound n E δ := grow (c.trans Nat.lt_two_pow_self.le) (by omega)
    exact RandomBits.grid ((RandomBits.local_line n k (3*u+1)).up
      (Nat.mul_le_mul x (Nat.mul_le_mul_right _ (Nat.add_le_add_right r 4)))) two
      (grow hb (by omega)) y

theorem local_grid (n : ℕ) (δ : ℝ) (hd : 2 ≤ D) (hu : 64*D ≤ u) (hb : b ≤ 2^u) :
    let k := Description.lengthBound D u
    Ready (Reduction.machine n k u) b (Reduction.padding u) (bound n (charge b u k) δ) := by
  obtain ⟨hk,hl⟩ := Reduction.lengths hd hu
  exact local_grid_for n δ (by omega : 1 ≤ Description.lengthBound D u) hl (by omega) hb

theorem fast_grid (n : ℕ) (δ : ℝ) (hu : 1 ≤ u) (hb : b ≤ 2^u) :
    Ready (Threshold.parity n u) b (2^u) (bound n (b*u) δ) := by
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have v : u ≤ b*u := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  have q : (Threshold.parity n u).queries b ≤ bound n (b*u) δ :=
    grow (Cost.fast_grid n hu hb) (by omega)
  have p : 1 ≤ (Threshold.parity n u).κ := length_pos _ _ _ _
  obtain ⟨hn,ha⟩ := room n (b*u) δ
  have e : Local.tol u/2 = 1/((2^(u+1) : ℕ):ℝ) := by
    rw [Local.tol,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_div]
  have y : (2^u)^2 ≤ bound n (b*u) δ := grow (power (le_refl _) 2) (by omega)
  refine ⟨parity_comm _ _,p,q,grid_cost _ (parity_line n u hn ha (pow2 (by omega))
    (Local.tol_pos _) Nat.lt_two_pow_self.le (tol_inv u).le e (pow2 (by omega)))
    p (grow hb (by omega)) q y,?_⟩
  intro two
  have x : (Threshold.parity n u).κ ≤ bound n (b*u) δ := grow
    (Cost.parity n u (Local.tol_pos _) Nat.lt_two_pow_self.le (tol_inv u).le) (by omega)
  exact RandomBits.grid ((RandomBits.parity_line n u (Local.tol u)).up
    (Nat.mul_le_mul x (Nat.mul_le_mul_right _ (by omega)))) two (grow hb (by omega)) y

end DNF.Arithmetic
