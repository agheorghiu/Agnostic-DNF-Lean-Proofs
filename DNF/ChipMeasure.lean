import DNF.ChipProgram

/-! Instrument the assembler. The count covers the descent into both
arms of forks and compositions, the wiring primitives, and the binary
digits written for literals. The state is a list with constant-time
prepend; only the final pass reverses it. -/
namespace DNF.Hardware
open Chip Run
variable {I : Type} {X Y : Port} {g n w : ℕ}

theorem length_literal (i : ℕ) : (Wire.literal (I := I) i).length ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [Wire.literal]; exact le_rfl
    | succ i =>
      rw [Wire.literal,List.length_cons]
      exact Nat.succ_le_succ ((ih _ (by omega)).trans (by omega))

def counted {X Y : Port} (s : Builder I g) :
    Chip X Y → X.Bundle I → Measured (Builder I g × Y.Bundle I)
  | pipe f h, x =>
    let a := counted s f x
    let b := counted a.value.1 h a.value.2
    ⟨b.value,a.visits+b.visits+1⟩
  | fork f h, x =>
    let a := counted s f x
    let b := counted a.value.1 h x
    ⟨(b.value.1,a.value.2,b.value.2),a.visits+b.visits+1⟩
  | lit i, _ =>
    let v := Wire.literal i
    ⟨(s,v),v.length+1⟩
  | pass, x => ⟨link s pass x,1⟩
  | left, x => ⟨link s left x,1⟩
  | right, x => ⟨link s right x,1⟩
  | fixed b, x => ⟨link s (fixed b) x,1⟩
  | logic t, x => ⟨link s (logic t) x,1⟩
  | low, x => ⟨link s low x,1⟩
  | drop, x => ⟨link s drop x,1⟩
  | shift, x => ⟨link s shift x,1⟩
  | push, x => ⟨link s push x,1⟩
  | empty, x => ⟨link s empty x,1⟩
  | head, x => ⟨link s head x,1⟩
  | tail, x => ⟨link s tail x,1⟩
  | cons, x => ⟨link s cons x,1⟩

theorem counted_ok (s : Builder I g) (c : Chip X Y) (x : X.Bundle I) :
    (counted s c x).value = link s c x ∧ (counted s c x).visits ≤ c.size := by
  induction c generalizing s with
  | pipe f h a b =>
    simp only [counted,link,size,(a s x).1,(b _ _).1]
    exact ⟨trivial,Nat.succ_le_succ (Nat.add_le_add (a _ _).2 (b _ _).2)⟩
  | fork f h a b =>
    simp only [counted,link,size,(a s x).1,(b _ _).1]
    exact ⟨trivial,Nat.succ_le_succ (Nat.add_le_add (a _ _).2 (b _ _).2)⟩
  | lit i => exact ⟨rfl,Nat.succ_le_succ (length_literal _)⟩
  | _ => exact ⟨rfl,le_rfl⟩

/-- Charge a pass over source code and input wires, writing the circuit
tree, checking its size, assembling its gates, and reversing the list.
This counts syntax and wire visits, with unary literal and address costs. -/
def construction (n g w : ℕ) (e : Emit.Code) :=
  let c := predictor w e
  let v := counted (Builder.start (g := g)) c (inputs n)
  n + e.size + 2*c.size + v.visits + v.value.1.count

theorem construction_bound {e : Emit.Code} (h : e.size * cost w + 4 ≤ g) :
    construction n g w e ≤ n + 5*g := by
  let c := predictor w e
  have bound : c.size ≤ g := (predictor_size w e).trans h
  have source := Nat.le_mul_of_pos_right e.size (show 0 < cost w by
    have := cost_floor w; omega)
  obtain ⟨eq,l⟩ := counted_ok (Builder.start (g := g)) c (inputs n)
  have m : (link (Builder.start (g := g)) c (inputs n)).1.count ≤ g :=
    (assemble_ok c bound (fun _ => false : Restriction.Word n)).1
  change n + e.size + 2*c.size + (counted (Builder.start (g := g)) c (inputs n)).visits +
    (counted (Builder.start (g := g)) c (inputs n)).value.1.count ≤ _
  rw [eq]
  omega

end DNF.Hardware
