import DNF.Chip

/-! During assembly, name the gate outputs by their order of creation.
Translate to a backward distance only when a gate actually reads the wire.
Bundles carry lists of these names, with implicit high zero bits. -/
namespace DNF.Hardware
variable {I : Type} {g : ℕ}

inductive Wire (I : Type)
  | input (i : I)
  | const (b : Bool)
  | result (j : ℕ)

namespace Wire

def ref (g k : ℕ) : Wire I → Boolean.Ref I g
  | .input i => .inl i
  | .const b => .inr (.inl b)
  | .result j =>
    if h : j < k ∧ k-1-j < g then .inr (.inr ⟨_,h.2⟩) else .inr (.inl false)

def read (u : I → Bool) (m : List Bool) : Wire I → Bool
  | .input i => u i
  | .const b => b
  | .result j => if j < m.length then m[m.length-1-j]?.getD false else false

theorem fetch (u : I → Bool) (m : List Bool) (h : m.length ≤ g) (a : Wire I) :
    Boolean.fetch u m (a.ref g m.length) = a.read u m := by
  cases a with
  | result j =>
    by_cases l : j < m.length
    · rw [ref,dif_pos ⟨l,by omega⟩,read,if_pos l]; rfl
    · rw [ref,dif_neg (by simp [l]),read,if_neg l]; rfl
  | _ => rfl

theorem last (u : I → Bool) (m v : List Bool) (b : Bool) :
    read u (v ++ b::m) (.result m.length) = b := by
  rw [read,if_pos (by simp; omega)]
  rw [show (v ++ b::m).length-1-m.length = v.length by simp,
    List.getElem?_append_right le_rfl]
  simp

abbrev Digits (I : Type) := List (Wire I)
abbrev Cell (I : Type) := Digits I × Digits I × Digits I
abbrev Row (I : Type) := List (Cell I)

def literal : ℕ → Digits I
  | 0 => []
  | i+1 => .const (decide ((i+1)%2 = 1)) :: literal ((i+1)/2)
termination_by i => i

def number (u : I → Bool) (m : List Bool) : Digits I → ℕ
  | [] => 0
  | a::l => 2 * number u m l + (a.read u m).toNat

def value (u : I → Bool) (m : List Bool) (r : Cell I) : Fraction :=
  (number u m r.1, number u m r.2.1, number u m r.2.2)

def blank : Cell I := ([],[],[.const true])

theorem literal_ok (u : I → Bool) (m : List Bool) (i : ℕ) :
    number u m (literal i) = i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [literal,number]
    | succ i =>
      rw [literal,number,ih _ (by omega),read,Chip.digit]
      omega

theorem first (u : I → Bool) (m : List Bool) (l : Digits I) :
    read u m (l.headD (.const false)) = decide (number u m l % 2 = 1) := by
  cases l with
  | nil => rfl
  | cons a l =>
    have bit (k : ℕ) (b : Bool) : b = decide ((2*k+b.toNat)%2 = 1) := by
      cases b <;> simp
    exact bit _ _

theorem rest (u : I → Bool) (m : List Bool) (l : Digits I) :
    number u m l.tail = number u m l / 2 := by
  cases l with
  | nil => simp [number]
  | cons a l =>
    rw [number,List.tail_cons]
    cases a.read u m <;> simp
    omega

theorem cell (u : I → Bool) (m : List Bool) (r : Row I) :
    value u m (r.headD blank) = (r.map (value u m)).headD (0,0,1) := by
  cases r <;> rfl

end Wire

@[reducible] def Port.Bundle (I : Type) : Port → Type
  | .pin => Wire I
  | .digits => Wire.Digits I
  | .row => Wire.Row I
  | .pair a b => a.Bundle I × b.Bundle I

def Port.resolve (u : I → Bool) (m : List Bool) :
    (P : Port) → P.Bundle I → P.Value
  | .pin, a => Wire.read u m a
  | .digits, l => Wire.number u m l
  | .row, r => r.map (Wire.value u m)
  | .pair a b, x => (resolve u m a x.1, resolve u m b x.2)

theorem resolve_rat (u : I → Bool) (m : List Bool) (r : Wire.Cell I) :
    rat.resolve u m r = Wire.value u m r := rfl

end DNF.Hardware
