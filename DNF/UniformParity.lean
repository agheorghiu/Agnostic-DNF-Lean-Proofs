import DNF.UniformPublic
import DNF.UniformProper

/-! Proper parity training with a public sign bit. This schedule has
polynomial time even when the degree bound varies with the input. -/
namespace DNF.Uniform
open Run Cost
variable {X : Domain} {n r : X → ℕ} {ε δ : X → ℚ}

theorem parity (a : Count X n) (b : Num X r) (e : Ratio X ε) (d : Ratio X δ)
    (he : ∀ x, 0 < (ε x:ℝ)) (hd : ∀ x, 0 < (δ x:ℝ))
    {signed : X → Bool} (sign : Idx X signed)
    (p : Poly X (fun x => Schedule.properLimit (n x) (r x) (ε x) (δ x))) :
    Trains X (fun x => Run.proper (n x) (r x) (signed x) (ε x) (δ x)) := by
  let R (x : X) := Parity.base (n x) (r x) (ε x) (δ x)
  have pr : Poly X R := p.mono fun x => parityLimit ..
  have u := (((b.lg.add (((Ratio.const 1).div e).bits)).add a.big.dim).add d.conf).add (.const 10)
  have w : Count X R := by
    apply (((Num.const 2).pow ((Count.const 60).mul u)).eq ?_).count pr
    intro x; rw [Schedule.bits_eq]; push_cast; rfl
  have h (x : X) := Parity.budget (n x) (r x) (he x) (hd x)
  have j := d.trials.count (pr.mono fun x => by
    rw [Schedule.trials_eq]
    exact grow (validation_trials (by norm_num : (0:ℝ) < 3/4)
      (by norm_num : 1/(3/4:ℝ) ≤ 2^1) (hd x)) (by omega))
  have g := e.div (Ratio.const 4)
  have t := g.searches (Ratio.const (1/8))
  have s := BucketData.plan a b g
  have hm (x : X) : Schedule.up (32/ε x)^2 ≤ R x := by
    rw [Schedule.up_eq]; push_cast; exact (h x).empirical
  have m := ((Ratio.const 32).div e).up.count
    (pr.mono fun x => (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hm x))
  have bound (x : X) : Schedule.properQueries (n x) (r x) (ε x) (δ x) ≤ R x := by
    rw [Schedule.proper_eq]
    have o : over (n x) ≤ dim (n x) := c2 Nat.lt_two_pow_self.le
    exact grow (Parity.query_bound _ _ (he x) (hd x)) (by omega)
  have c := (Num.const 2).mul (j.big.mul (t.big.mul s.rows.word)).succ
  have y := (e.validate d c).count (pr.mono fun x => (Nat.le_add_left _ _).trans (bound x))
  refine properBatch s w (fun x => (h x).base) (fun x => (h x).dimension)
    (fun x => (h x).address) ?_ hm m j y t b (pr.mono ?_) sign
  · intro x
    rw [Run.plan_eq]; push_cast; exact (h x).transform
  intro x
  have mp : 0 < Schedule.up (32/ε x)^2 := pow_pos (Nat.two_pow_pos _) _
  have jp : 0 < Schedule.trials (δ x) := Nat.succ_pos _
  exact (Nat.le_mul_of_pos_right _ mp).trans
    ((Nat.le_mul_of_pos_left _ jp).trans ((Nat.le_add_right _ _).trans (bound x)))
end DNF.Uniform
