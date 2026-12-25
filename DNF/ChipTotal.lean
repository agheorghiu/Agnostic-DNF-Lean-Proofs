import DNF.ChipOutput
import DNF.ChipMeasure

/-! Cost from a pool of rational expressions to the selected Boolean
program and one prediction, with two choices of wire access model. -/
namespace DNF
open Restriction
variable {n q t : ℕ}

namespace Hardware
open Run.Traversal
variable {p : Emit.Pool n}

def prepareCost (p : Emit.Pool n) (t : ℕ) :=
  ∑ i : Fin p.count, construction n (gates t) (width t) (p.candidate i)

theorem prepare_le (h : Safe p t) :
    prepareCost p t ≤ p.count * (n+5*gates t) := by
  refine le_trans (b := ∑ _ : Fin p.count, (n+5*gates t)) ?_ ?_
  · exact Finset.sum_le_sum fun i _ => construction_bound (h.2 i).1
  · simp

private theorem sum_size (B : ℕ) [h : Fact (4 ≤ B)] (hp : p.calls ≤ B ^ 49) (hn : n ≤ B) :
    Size B 512 (p.count * (n+5*(B^102*Chip.cost (B^112+1)+4)) +
      p.calls * (4*(B^102*Chip.cost (B^112+1)+4)+1 +
        ((increment (judgeBits p)).size + (comparePair (judgeBits p)).size))) := by
  have c : Size B 49 p.count := (counts p).1.trans hp
  have k : Size B 2 5 := le_trans (by decide : 5 ≤ (4:ℕ)^2) (Nat.pow_le_pow_left h.out _)
  have a := c.mul ((Size.basic hn).add (k.mul (unit_size B)))
  exact (a.add (work_size B p hp)).widen (by decide)

set_option exponentiation.threshold 512 in
theorem total_le (h : p.Within t) : prepareCost p t + work p t ≤ t := by
  have a := prepare_le (safe h)
  obtain ⟨_,_,_,_,_,R,hr,hn,b,_,c,_⟩ := h
  have le : R ≤ base t := (le_root R 9 t).mpr b
  letI : Fact (4 ≤ base t) := ⟨hr.trans le⟩
  have upper : base t ^ 512 ≤ t := (le_root (base t) 9 t).mp le_rfl
  exact (Nat.add_le_add_right a _).trans (le_trans (sum_size (base t)
    (p := p) (c.trans (Nat.pow_le_pow_left le _)) (hn.trans le)) upper)

theorem total (h : p.Within t) (x : Word n) :
    let d := programs p (gates t) (width t)
    prepareCost p t + visits p d references x ≤ t ∧
    prepareCost p t + visits p d probes x ≤ t*(t+1) := by
  intro d
  have a := visits_le p t d references x (le_refl 1) (fun e _ => by
    rw [mul_one]; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ e.bound))
  rw [mul_one] at a
  refine ⟨(Nat.add_le_add_left a _).trans (total_le h),?_⟩
  have b := visits_le p t d probes x (Nat.succ_pos (gates t)) (fun e y => (e.correct y).2)
  refine le_trans ?_ (Nat.mul_le_mul (total_le h) (Nat.succ_le_succ (budget (safe h))))
  rw [add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) b

end Hardware

namespace Verified
open Run
variable {Y : Type} {p : Program} {lab : Y → Score (Word n)}

/-- Combine the schedule bound with the complete pool compilation and
validation bound. The first summand uses the weights in `Traversal`;
the other summands use syntax, assembly and Boolean reference visits. -/
theorem Access.combined (h : Access p q t lab) (z : Word (p.execute n).coins)
    (r : Word (p.execute n).queries) (x : Word n) :
    let a := p.meter n h.1
    let u := p.candidates n h.1 z r
    let d := Hardware.programs u (Hardware.gates t) (Hardware.width t)
    let out := p.hardware n h.1 t z r
    (a.prepare z).value.1 = ((p.execute n).prepare z).1 ∧
    (out.eval x).1 = (((a.prepare z).value.2 r).value x).value ∧
    out.body.length ≤ t ∧
    ((p.execute n).coins + (a.prepare z).visits + ((a.prepare z).value.2 r).visits) +
      (Hardware.prepareCost u t + Hardware.visits u d Hardware.references x) ≤ 2*t ∧
    Hardware.prepareCost u t + Hardware.visits u d Hardware.probes x ≤ t*(t+1) := by
  intro a u d out
  obtain ⟨addr,value,limit⟩ := h.measured z r x
  obtain ⟨_,length,c⟩ := h.hardware z r
  obtain ⟨first,second⟩ := Hardware.total (h.emitted z r).1 x
  refine ⟨addr,(c x).1.trans value.symm,length,?_,second⟩
  rw [two_mul]
  refine Nat.add_le_add ?_ first
  rw [add_assoc]
  exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) limit

end Verified
end DNF
