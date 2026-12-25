import DNF.ChipBudget

/-! Compile all candidates before scoring. The final result is a stored
list of Boolean instructions with no training data or oracle as inputs.
The reference and sequential probe bounds include validation. -/
namespace DNF.Hardware
open Restriction
variable {n t g w : ℕ} {p : Emit.Pool n}

abbrev Batch (p : Emit.Pool n) (g : ℕ) := Vector (Stored.Program (Fin n) g) p.count

def programs (p : Emit.Pool n) (g w : ℕ) : Batch p g :=
  Vector.ofFn (fun i => build n g w (p.candidate i))

def best (p : Emit.Pool n) (d : Batch p g) :=
  selectIndex p (judgeBits p) (fun i x => (d[i].eval x).1)

def winner (p : Emit.Pool n) (d : Batch p g) := d[best p d]

def train (p : Emit.Pool n) (t : ℕ) :=
  winner p (programs p (gates t) (width t))

theorem best_ok (h : Safe p t) :
    best p (programs p (gates t) (width t)) = p.index := by
  apply selectIndex_ok
  · exact lt_of_le_of_lt (by unfold judgeBits; omega) Nat.lt_two_pow_self
  · exact lt_of_le_of_lt (by unfold judgeBits; omega) Nat.lt_two_pow_self
  intro i x
  simpa [programs] using (h.2 i).2 x

theorem train_ok (h : Safe p t) (x : Word n) :
    ((train p t).eval x).1 = (p.winner.predict x).1 := by
  refine (congrArg (fun i : Fin p.count =>
    ((programs p (gates t) (width t))[i].eval x).1) (best_ok h)).trans ?_
  simpa [programs,Emit.Pool.winner] using (h.2 p.index).2 x

/-- Include creating each program once, one comparison for each
candidate, and one increment for every candidate-test pair. -/
def overhead (p : Emit.Pool n) (d : Batch p g) :=
  ∑ i : Fin p.count, (d[i].body.length + (comparePair (judgeBits p)).size +
    p.tests * (increment (judgeBits p)).size)

def visits (p : Emit.Pool n) (d : Batch p g)
    (cost : Stored.Program (Fin n) g → Word n → ℕ) (x : Word n) :=
  overhead p d + (∑ i : Fin p.count, ∑ j : Fin p.tests, cost d[i] (p.sample j).1) +
    cost (winner p d) x

def references (d : Stored.Program (Fin n) g) (_ : Word n) := 3*d.body.length+1
def probes (d : Stored.Program (Fin n) g) (x : Word n) := (d.eval x).2

theorem visits_le (p : Emit.Pool n) (t : ℕ) (d : Batch p (gates t))
    (cost : Stored.Program (Fin n) (gates t) → Word n → ℕ) (x : Word n)
    {k : ℕ} (hk : 1 ≤ k) (bound : ∀ e y, cost e y ≤ (3*gates t+1)*k) :
    visits p d cost x ≤ work p t * k := by
  let a := (increment (judgeBits p)).size
  let b := (comparePair (judgeBits p)).size
  let g := gates t
  have h : overhead p d ≤ p.count * (g+b+p.tests*a) := by
    refine le_trans (b := ∑ _ : Fin p.count, (g+b+p.tests*a)) ?_ ?_
    · exact Finset.sum_le_sum fun i _ =>
        Nat.add_le_add_right (Nat.add_le_add_right d[i].bound b) (p.tests*a)
    · simp
  have s : (∑ i : Fin p.count, ∑ j : Fin p.tests, cost d[i] (p.sample j).1) ≤
      p.count * (p.tests * ((3*g+1)*k)) := by
    refine le_trans (b := ∑ _ : Fin p.count, ∑ _ : Fin p.tests, (3*g+1)*k) ?_ ?_
    · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => bound _ _
    · simp
  have o := h.trans (Nat.le_mul_of_pos_right _ hk)
  refine (Nat.add_le_add (Nat.add_le_add o s) (bound _ _)).trans ?_
  change _ ≤ (p.count*(p.tests+1)+1)*(4*g+1+(a+b))*k
  rw [← mul_assoc p.tests,← mul_assoc p.count,← add_mul,← add_mul]
  apply Nat.mul_le_mul_right
  nlinarith [Nat.zero_le (p.count*p.tests*g),Nat.zero_le (p.count*p.tests*b),
    Nat.zero_le (p.count*a),Nat.zero_le (p.count*g)]

theorem visits_ok (h : Safe p t) (x : Word n) :
    let d := programs p (gates t) (width t)
    visits p d references x ≤ t ∧ visits p d probes x ≤ t*(t+1) := by
  intro d
  constructor
  · have a := visits_le p t d references x (le_refl 1) (fun e _ => by
      rw [mul_one]; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ e.bound))
    rw [mul_one] at a
    exact a.trans h.1
  · exact (visits_le p t d probes x (Nat.succ_pos (gates t)) (fun e y => (e.correct y).2)).trans
      (Nat.mul_le_mul h.1 (Nat.succ_le_succ (budget h)))

end DNF.Hardware
