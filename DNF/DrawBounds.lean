import DNF.RandomPrefix

/-! Instantiate the draw certificates with the public parameters.
All tables, including the local template truth tables, fit in the
same size scale as the other arrays. -/
noncomputable section
namespace DNF.Dynamic
open Restriction Arithmetic Cost
variable {n R k l t b m u D E : ℕ}

theorem bin_bound {t l : ℕ} (h : t ≤ 2^l) :
    Bucket.bins t ≤ 2^(4+l*2+1) :=
  pow2 (c2 (more (times (by decide : 16 ≤ 2^4) (power h _))))

theorem localLine [Fact (4 ≤ R)] (hn : n ≤ R) (ha : Bucket.bits n ≤ R)
    (hp : 2^(16*l+over n+20) ≤ R) (hk : 2^k ≤ R) (hl : k+1 ≤ 2^l)
    (hc : Fintype.card (Pool n k l) ≤ R) (hw : (Reduction.line n k l).κ ≤ R) :
    Draw R (R^9) (Reduction.line n k l).tape (LineCost R) := by
  have h : 2*Local.denom l ≤ R := by
    rw [den,← pow_succ']
    exact (pow2 (by omega : 2+l*2+1 ≤ 16*l+over n+20)).trans hp
  have hq : (Local.settings n k l).q ≤ R :=
    (Cost.grow (bin_bound ((batch_le k l).trans Nat.lt_two_pow_self.le)) (by omega)).trans hp
  have e : Local.colors k = 2^(lg k+1) := (pow_succ' _ _).symm
  have i : Local.colors k ≤ R := by
    have a : lg k ≤ l := c2 hl
    rw [e]; exact (pow2 (by omega : lg k+1 ≤ 16*l+over n+20)).trans hp
  exact line (A := Local.engine (Naming.all n k) n l) (γ := Local.stepSize l) (η := Local.tol l)
    (localSearch _ _ ⟨_,rfl⟩ hq ⟨_,e⟩ i hn ha
      ((Cost.grow (pow2 (plan_cap n k l)) (by omega)).trans hp)
      ((Cost.grow (trial_cap k l) (by omega)).trans hp) hk h)
    hc (Local.integral _ _) (show Local.denom l ≤ R by omega) rfl hw hn

theorem parityLineFor [hr : Fact (4 ≤ R)] (hn : n ≤ R) (ha : Bucket.bits n ≤ R)
    (hw : 2^(16*u+2*over n+48) ≤ R) (ht : t ≤ 2^u) :
    Draw R (R^9) (Parity.line n t (Local.tol u)) (LineCost R) := by
  let η := Local.tol u
  have he : 0 < η := Local.tol_pos _
  have hi : 1/η ≤ 2^u := (tol_inv u).le
  have h : 1/(η/2) ≤ 2^(u+1) := by
    rw [one_div_div,pow_succ,← mul_one_div]; linarith
  have step : η/2 = 1/((2^(u+1) : ℕ):ℝ) := by
    rw [show η = Local.tol u from rfl,Local.tol,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_div]
  have r := (Cost.repeats (half_pos he) h (slack (half_pos he) h hi)).trans Nat.lt_two_pow_self.le
  have z := pow2 (buckets n ht (half_pos he) h)
  have q := bin_bound ht
  have base := hr.out
  refine line (A := Parity.engine n t η) (γ := η/2) (η := η)
    ((paritySearch _ ⟨_,rfl⟩ ((Cost.grow q (by omega)).trans hw) hn ha
      ((Cost.grow z (by omega)).trans hw) ((Cost.grow r (by omega)).trans hw)).up
      (Nat.pow_le_pow_right (by omega) (by decide))) ?_
    (fun _ _ _ _ => Local.int_sign ((Walsh.cube n).sign _))
    ((pow2 (by omega : u+1 ≤ 16*u+2*over n+48)).trans hw) step
    ((Cost.parity n t he ht hi).trans hw) hn
  simp only [Parity.Candidates,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Word,Fintype.card_fun,Fintype.card_bool]
  exact (Cost.grow (more (times r z)) (by omega)).trans hw

theorem parityLine [Fact (4 ≤ R)] (hn : n ≤ R) (ha : Bucket.bits n ≤ R)
    (hw : 2^(16*u+2*over n+48) ≤ R) :
    Draw R (R^9) (Threshold.parity n u).tape (LineCost R) :=
  parityLineFor hn ha hw Nat.lt_two_pow_self.le

structure Prepared (A : Algorithm n) (b m R : ℕ) [NeZero b] [NeZero m] : Prop where
  comm : A.tape.Commutable
  dimension : n ≤ R
  positive : 1 ≤ A.κ
  size : A.queries b ≤ R
  sampling : Draw R (R^12) (Color.tapes A.tape b m) (Grid A.tape R)

variable [NeZero b]

theorem localGridFor (n : ℕ) (δ : ℝ) (bk : 1 ≤ k) (hl : k+1 ≤ 2^(3*u+1)) (hu : 1 ≤ u)
    (hb : b ≤ 2^u) (hp : Dyadic b) :
    Prepared (Reduction.machine n k u) b (Reduction.padding u) (bound n (charge b u k) δ) := by
  let E := charge b u k
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have a : b*u ≤ E := Nat.le_add_right _ _
  have v : u ≤ b*u := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  have c : k ≤ E := (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide : 1 < 2)
    (by omega : 1 < 2*k))).trans (Nat.le_add_left _ _)
  obtain ⟨hn,ha⟩ := room n E δ
  have p := local_grid_for n δ bk hl hu hb
  have x : (Reduction.machine n k u).κ ≤ bound n E δ := Cost.grow (Cost.line n bk hl) (by omega)
  have y : Reduction.padding u^2 ≤ bound n E δ :=
    Cost.grow (power (le_refl (2^(3*u+1))) 2) (by omega)
  change Prepared (Reduction.machine n k u) b (Reduction.padding u) (bound n E δ)
  refine ⟨p.comm,hn,p.positive,p.size,grid _ ?_ hp hn p.positive (Cost.grow hb (by omega)) p.size y⟩
  exact localLine hn ha (pow2 (by omega)) (pow2 (by omega)) hl
    (Cost.grow (candidates_for n bk hl hu (NeZero.pos b)) (by change 200*E+_ ≤ _; omega)) x

theorem localGrid (n : ℕ) (δ : ℝ) (hd : 2 ≤ D) (hu : 64*D ≤ u)
    (hb : b ≤ 2^u) (hp : Dyadic b) :
    let k := Description.lengthBound D u
    Prepared (Reduction.machine n k u) b (Reduction.padding u) (bound n (charge b u k) δ) := by
  obtain ⟨hk,hl⟩ := Reduction.lengths hd hu
  exact localGridFor n δ (by omega : 1 ≤ Description.lengthBound D u) hl (by omega) hb hp

theorem fastGrid (n : ℕ) (δ : ℝ) (hu : 1 ≤ u) (hb : b ≤ 2^u) (hp : Dyadic b) :
    Prepared (Threshold.parity n u) b (2^u) (bound n (b*u) δ) := by
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have v : u ≤ b*u := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  obtain ⟨hn,ha⟩ := room n (b*u) δ
  have p := Arithmetic.fast_grid n δ hu hb
  have y : (2^u)^2 ≤ bound n (b*u) δ := Cost.grow (power (le_refl _) 2) (by omega)
  exact ⟨p.comm,hn,p.positive,p.size,grid _ (parityLine hn ha (pow2 (by omega)))
    hp hn p.positive (Cost.grow hb (by omega)) p.size y⟩

end DNF.Dynamic
