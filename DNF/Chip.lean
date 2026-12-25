import DNF.Stored

/-! A constructive circuit language. Composition connects the outputs of
one circuit to the inputs of the next, with fan-out at `fork`. The only
logic element is a three-input Boolean gate with an eight-bit table.

`ℕ` represents a bundle of binary wires, least significant bit first,
with zero padding. `low`, `drop`, `push` and `shift` are wiring. There
are no arithmetic primitives on bundles. A bank is a row of triples
(positive numerator, negative numerator, denominator); its constructors
also just connect wires. Input and bank lengths are fixed by the code.
The size includes routing nodes, and even charges constants in unary. -/
namespace DNF.Hardware

abbrev Fraction := ℕ × ℕ × ℕ
abbrev Bank := List Fraction
abbrev Registers := Bank × Bank × Bank × Bank

inductive Port
  | pin
  | digits
  | row
  | pair (a b : Port)

scoped infixr:35 " ×ₚ " => Port.pair

abbrev rat := Port.digits ×ₚ .digits ×ₚ .digits
abbrev regs := Port.row ×ₚ .row ×ₚ .row ×ₚ .row

@[reducible] def Port.Value : Port → Type
  | .pin => Bool
  | .digits => ℕ
  | .row => Bank
  | .pair a b => a.Value × b.Value

inductive Chip : Port → Port → Type
  | pass {X} : Chip X X
  | left {X Y} : Chip (X ×ₚ Y) X
  | right {X Y} : Chip (X ×ₚ Y) Y
  | pipe {X Y Z} : Chip X Y → Chip Y Z → Chip X Z
  | fork {X Y Z} : Chip X Y → Chip X Z → Chip X (Y ×ₚ Z)
  | fixed {X} (b : Bool) : Chip X .pin
  | logic (t : Stored.Table) : Chip (.pin ×ₚ .pin ×ₚ .pin) .pin
  | lit {X} (i : ℕ) : Chip X .digits
  | low : Chip .digits .pin
  | drop : Chip .digits .digits
  | shift : Chip .digits .digits
  | push : Chip (.pin ×ₚ .digits) .digits
  | empty {X} : Chip X .row
  | head : Chip .row rat
  | tail : Chip .row .row
  | cons : Chip (rat ×ₚ .row) .row

namespace Chip
variable {X Y Z : Port}

scoped infixr:65 " ⋙ᶜ " => Chip.pipe

def run {X Y : Port} : Chip X Y → X.Value → Y.Value
  | pass, x => x
  | left, x => x.1
  | right, x => x.2
  | pipe f g, x => g.run (f.run x)
  | fork f g, x => (f.run x,g.run x)
  | fixed b, _ => b
  | logic t, x => Stored.lookup t x.1 x.2.1 x.2.2
  | lit i, _ => i
  | low, x => decide ((x : ℕ) % 2 = 1)
  | drop, x => (x : ℕ)/2
  | shift, x => 2*(x : ℕ)
  | push, x => 2*(x.2 : ℕ) + x.1.toNat
  | empty, _ => []
  | head, v => v.headD (0,0,1)
  | tail, v => v.tail
  | cons, x => x.1 :: x.2

def size {X Y : Port} : Chip X Y → ℕ
  | pipe f g => f.size + g.size + 1
  | fork f g => f.size + g.size + 1
  | lit i => i+1
  | pass | left | right | fixed _ | logic _ | low | drop | shift | push
  | empty | head | tail | cons => 1

def gate (f : Bool → Bool → Bool → Bool) (a b c : Chip X .pin) :=
  fork a (fork b c) ⋙ᶜ logic (Stored.table f)

theorem run_gate (f : Bool → Bool → Bool → Bool) (a b c : Chip X .pin) (x : X.Value) :
    (gate f a b c).run x = f (a.run x) (b.run x) (c.run x) := by
  simp only [gate,run,Stored.lookup_table]

theorem size_gate (f : Bool → Bool → Bool → Bool) (a b c : Chip X .pin) :
    (gate f a b c).size = a.size + b.size + c.size + 4 := by
  simp only [gate,size]; omega

abbrev Args := Port.pin ×ₚ .digits ×ₚ .digits
def x : Chip Args .digits := right ⋙ᶜ left
def y : Chip Args .digits := right ⋙ᶜ right

def select : ℕ → Chip Args .digits
  | 0 => lit 0
  | n+1 =>
    let lo := gate (fun b u v => if b then u else v) left (x ⋙ᶜ low) (y ⋙ᶜ low)
    let hi := fork left (fork (x ⋙ᶜ drop) (y ⋙ᶜ drop)) ⋙ᶜ select n
    fork lo hi ⋙ᶜ push

def carry (b u v : Bool) := decide (2 ≤ b.toNat + u.toNat + v.toNat)
def borrow (b u v : Bool) := decide (u.toNat < v.toNat + b.toNat)
def oddBit (b u v : Bool) := decide ((b.toNat + u.toNat + v.toNat) % 2 = 1)
def next (f : Bool → Bool → Bool → Bool) : Chip Args Args :=
  fork (gate f left (x ⋙ᶜ low) (y ⋙ᶜ low)) (fork (x ⋙ᶜ drop) (y ⋙ᶜ drop))
def parity := gate oddBit (left : Chip Args .pin) (x ⋙ᶜ low) (y ⋙ᶜ low)

def plus : ℕ → Chip Args .digits
  | 0 => fork left (lit 0) ⋙ᶜ push
  | n+1 => fork parity (next carry ⋙ᶜ plus n) ⋙ᶜ push

def minus : ℕ → Chip Args (.digits ×ₚ .pin)
  | 0 => fork (lit 0) left
  | n+1 =>
    fork parity (next borrow ⋙ᶜ minus n) ⋙ᶜ
      fork (fork (gate (fun a lt _ => a && !lt) left (right ⋙ᶜ right) (fixed false))
        (right ⋙ᶜ left) ⋙ᶜ push) (right ⋙ᶜ right)

def add (n : ℕ) : Chip (.digits ×ₚ .digits) .digits := fork (fixed false) pass ⋙ᶜ plus n
def sub (n : ℕ) : Chip (.digits ×ₚ .digits) (.digits ×ₚ .pin) := fork (fixed false) pass ⋙ᶜ minus n
def isZero (n : ℕ) : Chip .digits .pin :=
  fork (lit 0) pass ⋙ᶜ sub n ⋙ᶜ right ⋙ᶜ gate (fun a _ _ => !a) pass pass pass

variable {n m a b : ℕ}

theorem half (a : ℕ) (ha : a < 2^(n+1)) : a/2 < 2^n := by rw [pow_succ] at ha; omega

theorem flag (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem digit (k : ℕ) : (decide (k % 2 = 1)).toNat = k%2 := by
  rw [flag]; split <;> omega

theorem run_select (u : Bool) (ha : a < 2^n) (hb : b < 2^n) :
    (select n).run (u,a,b) = if u then a else b := by
  induction n generalizing a b with
  | zero => simp only [pow_zero] at *; simp only [select,run,Port.Value]; split <;> omega
  | succ n ih =>
    simp only [select,run_gate,run,x,y,ih (half a ha) (half b hb)]
    cases u <;> simp [digit,Port.Value] <;> omega

theorem run_plus (u : Bool) (ha : a < 2^n) (hb : b < 2^n) :
    (plus n).run (u,a,b) = a+b+u.toNat := by
  induction n generalizing a b u with
  | zero => simp only [pow_zero] at *; simp only [plus,run,Port.Value]; omega
  | succ n ih =>
    simp only [plus,next,parity,x,y,run,run_gate,ih _ (half a ha) (half b hb)]
    have hu : u.toNat ≤ 1 := by cases u <;> decide
    simp only [carry,oddBit,digit]
    simp only [flag,Port.Value]
    split_ifs <;> omega

theorem run_minus (u : Bool) (ha : a < 2^n) (hb : b < 2^n) :
    (minus n).run (u,a,b) = (a-b-u.toNat, decide (a < b+u.toNat)) := by
  induction n generalizing a b u with
  | zero =>
    simp only [pow_zero] at *
    rw [show a = 0 by omega,show b = 0 by omega]
    cases u <;> rfl
  | succ n ih =>
    simp only [minus,next,parity,x,y,run,run_gate,ih _ (half a ha) (half b hb)]
    have hu : u.toNat ≤ 1 := by cases u <;> decide
    simp only [borrow,oddBit,digit]
    simp only [flag,Port.Value]
    have lt : (a/2 < b/2 + (if a%2 < b%2+u.toNat then 1 else 0)) ↔ a < b+u.toNat := by
      split <;> omega
    simp only [lt,Prod.mk.injEq,true_and,and_true]
    by_cases l : a < b+u.toNat <;> simp [l,digit] <;> split_ifs <;> omega

theorem run_add (ha : a < 2^n) (hb : b < 2^n) :
    (add n).run (a,b) = a+b := by simp [add,run,run_plus false ha hb]

theorem run_sub (ha : a < 2^n) (hb : b < 2^n) :
    (sub n).run (a,b) = (a-b, decide (a < b)) := by simp [sub,run,run_minus false ha hb]

theorem run_isZero (ha : a < 2^n) : (isZero n).run a = decide (a = 0) := by
  simp [isZero,run,run_gate,run_sub (Nat.two_pow_pos n) ha,Nat.pos_iff_ne_zero]

theorem size_select (n : ℕ) : (select n).size ≤ 40*n+1 := by
  induction n <;> simp only [select,size,size_gate,x,y] <;> omega

theorem size_add (n : ℕ) : (add n).size ≤ 50*n+10 := by
  have : (plus n).size ≤ 50*n+5 := by
    induction n <;> simp only [plus,next,parity,size,size_gate,x,y] <;> omega
  simp only [add,size]; omega

theorem size_sub (n : ℕ) : (sub n).size ≤ 80*n+10 := by
  have : (minus n).size ≤ 80*n+5 := by
    induction n <;> simp only [minus,next,parity,size,size_gate,x,y] <;> omega
  simp only [sub,size]; omega

theorem size_isZero (n : ℕ) : (isZero n).size ≤ 80*n+32 := by
  simp only [isZero,size,size_gate]; have := size_sub n; omega

end Chip
end DNF.Hardware
