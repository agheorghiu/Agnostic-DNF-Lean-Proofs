import DNF

/-! Small executable checks, separate from the proofs. These dimensions
exercise the code paths without using the very large confidence bounds. -/
namespace DNF.Smoke
open Restriction

-- A repeated address keeps the average at its first occurrence.
def repeatPoint : Fin 2 → Word 1 := fun _ _ => false
#guard Run.table repeatPoint (fun (_ : Fin 2) (i : Fin 2) => decide (i = 0)) 1 == 1
#guard Run.minimum (fun i : Fin 3 => if i = 0 then (1:ℚ) else 0) == 1

def plan : Bucket.Plan 1 := ⟨Bucket.bits 1,1,1,Bucket.binary 1⟩
def learner := Run.properBatch plan true 1 1 1 1 2

-- A one-bin parity search, followed by validation on two points.
def agree (z : Word learner.coins) (y : Bool) : Bool :=
  let batch := learner.prepare z
  let r : Word learner.queries := fun _ => y
  let p := Emit.proper plan true 1 1 1 1 2 z r
  let e := p.winner
  [false,true].all fun b =>
    let x : Word 1 := fun _ => b
    let w := (e.predict x).1
    w == batch.2 r x && e.checked 16 (Emit.Input x) == some (Emit.bit w)

#guard agree (fun _ => false) true
#guard agree (fun i => decide (i.val % 2 = 0)) false

-- Check the bound on a partial row product even when the final value is zero.
def row : Emit.Code := .prod [.num 0, .num 4, .num 4]
#guard row.checked 3 (fun _ _ => 0) == none
#guard row.checked 4 (fun _ _ => 0) == some 0

-- The small tests below use direct width and gate limits. The full
-- theoretical budgets for a learning problem are much larger.
def identityCode : Emit.Code :=
  .bind .state [.gate .div (.num 1) (.num 2)]
    (.gate .lt (.read .state 0) (.read .input 0))

def compareBits : Bool :=
  let d := Hardware.build 1 1000000000 2 identityCode
  !d.body.isEmpty && [false,true].all fun b =>
    let x : Word 1 := fun _ => b
    (d.eval x).1 == b && (d.eval x).1 == (identityCode.predict x).1

#guard compareBits

-- The two best candidates tie on both examples. The first one wins.
def pool : Emit.Pool 1 :=
  Emit.Pool.make (fun i : Fin 3 => if i = 0 then .num 0 else .read .input 0)
    (fun j : Fin 2 => (fun _ => decide (j = 0),decide (j = 0)))

def chooseBits : Bool :=
  let d := Hardware.programs pool 1000 2
  Hardware.best pool d == 1 && pool.index == Hardware.best pool d &&
    ((Hardware.winner pool d).eval (fun _ => true)).1

#guard chooseBits

-- The loop and scan bodies both receive (index or leaf, (state, input)).
-- The scan must charge the two occurrences of the same subtree separately.
open Uniform
def pushBit : Prog := .act (.push true) (.act .fst (.act .snd .arg))
def ones : Prog := .loop .arg .zero pushBit
def twice : Data := .cat (.num 0) (.num 0)

#guard ones.run (.num 3) == (.num 7,42)
#guard (Prog.scan .arg .zero pushBit).run (.cat twice twice) == (.num 15,38)
#guard (Prog.branch .arg .zero ones).run (.num 100) == (.num 0,3)

-- Coordinate 0 is the low bit; high zeroes do not change the word length.
def sites : Fin 2 → Word 4 := fun i j => decide (i.val = j.val % 2)
#guard (Uniform.lookup (addresses sites) 0).val == 5
#guard (Uniform.lookup (addresses sites) 1).val == 10

-- Exercise the serialized evaluator on both inputs of a one-bit predictor.
def imageTest : Bool :=
  let a := Hardware.predictor 2 identityCode
  let code := image a
  decide (volume code ≤ 256*a.size) && [false,true].all fun b =>
    let x : Word 1 := fun _ => b
    let regs := bus Hardware.regs (Hardware.banks (Emit.registers x))
    (execute code (.pair regs (.num 0))).fst.yes == b

#guard imageTest

end DNF.Smoke
