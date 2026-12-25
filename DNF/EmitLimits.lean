import DNF.EmitCircuit

/-! Precision and work for the entire vector of predictors, scored on
every validation example, followed by one use of the selected program.
`charge` uses the cubic Boolean operation budget from `BitCost`, with
slack for the fixed number of score operations per comparison. -/
namespace DNF.Emit
open Restriction Arithmetic Run.Traversal
variable {n R t : ℕ}

namespace Pool
variable (p : Pool n)

def charge (cap : ℕ) (x : Word n) :=
  (p.totalSize+p.visits x)*(16*(Boolean.cost (cap+1)+1))

/-- Give all candidates a common gate budget. It covers evaluating
each of them on the validation sample and evaluating the winner once. -/
def Circuits (t : ℕ) :=
  ∃ g, p.calls*g ≤ t ∧ ∀ i, ∃ d : Boolean.Netlist (Fin n) g,
    ∀ x, d.eval x = ((p.candidate i).predict x).1

def Within (t : ℕ) :=
  p.Circuits t ∧ ∃ cap ≤ t,
    (∀ i, Sized cap (p.scores.value i) ∧ ∀ x : Word n,
      (p.candidate i).checked cap (Input x) = some (bit ((p.candidate i).predict x).1)) ∧
    (∀ x : Word n, p.totalSize + p.visits x ≤ t ∧ p.charge cap x ≤ t) ∧
    ∃ R, 4 ≤ R ∧ n ≤ R ∧ R^512 ≤ t ∧ cap = R^112 ∧ p.calls ≤ R^49 ∧
      ∀ i, (p.candidate i).size ≤ R^102

theorem score_fit (i : Fin p.count) :
    Fits (2*p.tests) (p.scores.value i:ℝ) := by
  let f := fun j => (1-Run.label (p.sample j).2*Run.label (p.run i (p.sample j).1).value)/2
  have lo (j) : Fits 0 (f j:ℝ) := by
    dsimp only [f]
    cases (p.sample j).2 <;> cases (p.run i (p.sample j).1).value <;>
      norm_num [Run.label] <;> first | exact Fits.zero | exact Fits.one
  have sum (s : Finset (Fin p.tests)) : Fits s.card (∑ j ∈ s, (f j:ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Fits.zero
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.card_insert_of_not_mem hj]
      simpa using (lo j).add ih
  have u := sum Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at u
  simp only [scores,Run.Meter.scores,Run.Measured.values]
  rw [Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,div_eq_mul_inv,two_mul]
  exact u.mul (Fits.nat Nat.lt_two_pow_self.le).inv

variable [hr : Fact (4 ≤ R)]

theorem cap_size : width (bankBits R) (R^102) ≤ R^112 := by
  have r := Size.basic (le_refl R)
  have two := Size.basic (by have := hr.out; omega : 2 ≤ R)
  have h : Size R 7 (bankBits R) :=
    (((r.mul (two.mul r).inc).add r).add ((Size.basic hr.out).mul r)).inc
  have s : Size R 102 (R^102) := le_rfl
  exact ((h.mul s.inc).add s).widen (by decide)

set_option exponentiation.threshold 512 in
theorem unit_cost : Size R 348 (16*(Boolean.cost (R^112+1)+1)) := by
  have two := Size.basic (by have := hr.out; omega : 2 ≤ R)
  have s : Size R 112 (R^112) := le_rfl
  have h : Size R 113 (R^112+1+1) := by
    rw [add_assoc]
    exact s.add two
  have l : Size R (113*3) ((R^112+1+1)^3) := by
    rw [Size,pow_mul]; exact Nat.pow_le_pow_left h 3
  have k : Size R 6 2048 :=
    le_trans (by decide : 2048 ≤ (4:ℕ)^6) (Nat.pow_le_pow_left hr.out _)
  have c : Size R 345 (Boolean.cost (R^112+1)) := (Boolean.cubic _).trans (k.mul l)
  have a : Size R 2 16 := Nat.pow_le_pow_left hr.out 2
  exact a.mul c.inc

theorem within (h : p.Valid R) (hn : n ≤ R) (count : p.calls ≤ R^49) (bound : R^512 ≤ t) :
    p.Within t := by
  have c : Size R 49 p.count := (Nat.le_mul_of_pos_right _ (Nat.succ_pos p.tests)).trans
    ((Nat.le_succ _).trans count)
  have tests : Size R 49 p.tests := (Nat.le_succ _).trans
    ((Nat.le_mul_of_pos_left _ (NeZero.pos p.count)).trans ((Nat.le_succ _).trans count))
  have cap : Size R 112 (R^112) := le_rfl
  have s : Size R 102 (R^102) := le_rfl
  have k : Size R 49 p.calls := count
  refine ⟨?_,R^112,le_trans (cap.widen (by decide : 112 ≤ 512)) bound,?_,?_,
    R,hr.out,hn,bound,rfl,count,?_⟩
  · have unit := unit_cost (R := R)
    refine ⟨_,le_trans ((k.mul (s.mul unit)).widen (by decide)) bound,fun i => ?_⟩
    obtain ⟨_,g⟩ := h i (fun _ => false)
    exact Code.netlist (h i) ((width_mono g.2).trans cap_size)
      (Nat.mul_le_mul g.2 (by omega))
  · intro i
    have le := (Size.basic (by have := hr.out; omega : 2 ≤ R)).mul tests
    refine ⟨((p.score_fit i).up (le.widen (by decide : 1+49 ≤ 112))).sized,fun x => ?_⟩
    obtain ⟨y,g⟩ := h i x
    rw [(g.3.checked (input_ready x) ((width_mono g.2).trans cap_size)).2,
      (Code.predict_ok g.1).1,g.1]
  · intro x
    obtain ⟨a,b⟩ := p.measured h x
    have l : Size R 151 p.totalSize := a.trans (c.mul s)
    have u : Size R 152 (p.visits x) := b.trans (k.mul s.inc)
    exact ⟨le_trans ((l.add u).widen (by decide)) bound,
      le_trans (((l.add u).mul unit_cost).widen (by decide)) bound⟩
  · intro i
    obtain ⟨_,g⟩ := h i (fun _ => false)
    exact g.2

end Pool
end DNF.Emit
