import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Bounded fan-in Boolean circuits with sharing. A wire is identified
with its value on all admissible inputs. A gate may read three existing
wires and implement any truth table on those three bits. -/
namespace DNF.Boolean
variable {X : Type}
abbrev Wires (X : Type) := Set (X → Prop)
variable {S T U : Wires X} {p q r f : X → Prop} {a b c n m : ℕ}

def Bit (S : Wires X) (p : X → Prop) := p ∈ S ∨ ∃ b, p = fun _ => b

theorem fixed (S : Wires X) (p : Prop) : Bit S (fun _ => p) := .inr ⟨p,rfl⟩

/-- The output is determined by the three inputs. Equivalently it has a
fixed eight-entry truth table, even if some input triples never occur. -/
def Gate (p q r f : X → Prop) :=
  ∀ x y, (p x ↔ p y) → (q x ↔ q y) → (r x ↔ r y) → (f x ↔ f y)

theorem Gate.table (h : Gate p q r f) :
    ∃ g : Prop → Prop → Prop → Prop, ∀ x, f x ↔ g (p x) (q x) (r x) :=
  ⟨fun i j k => ∃ y, (i ↔ p y) ∧ (j ↔ q y) ∧ (k ↔ r y) ∧ f y,
    fun x => ⟨fun hx => ⟨x,Iff.rfl,Iff.rfl,Iff.rfl,hx⟩,
      fun ⟨y,i,j,k,hy⟩ => (h x y i j k).mpr hy⟩⟩

inductive Steps : Wires X → Wires X → ℕ → Prop
  | nil {S} : Steps S S 0
  | gate {S p q r f} (hp : Bit S p) (hq : Bit S q) (hr : Bit S r)
      (h : Gate p q r f) : Steps S (insert f S) 1
  | seq {S T U a b} (s : Steps S T a) (t : Steps T U b) : Steps S U (a+b)
  | pad {S T a b} (s : Steps S T a) (le : a ≤ b) : Steps S T b

theorem Steps.keep (h : Steps S T a) : S ⊆ T := by
  induction h with
  | nil => exact Set.Subset.refl _
  | gate => exact Set.subset_insert _ _
  | seq _ _ i j => exact i.trans j
  | pad _ _ i => exact i

theorem Bit.more (h : Bit S p) (s : Steps S T a) : Bit T p :=
  Or.imp_left (fun e => s.keep e) h

def Makes (S : Wires X) (a : ℕ) (P : Wires X → Prop) :=
  ∃ T, Steps S T a ∧ P T

theorem gate (hp : Bit S p) (hq : Bit S q) (hr : Bit S r)
    (h : Gate p q r f) : Makes S 1 (fun T => Bit T f) :=
  ⟨_,.gate hp hq hr h,.inl (Set.mem_insert _ _)⟩

abbrev Num (X : Type) := X → ℕ
def low (u : Num X) : X → Prop := fun x => u x % 2 = 1
def half (u : Num X) : Num X := fun x => u x / 2
def digit (u : Num X) (i : ℕ) : X → Prop := fun x => u x / 2^i % 2 = 1

structure Has (S : Wires X) (n : ℕ) (u : Num X) : Prop where
  bound : ∀ x, u x < 2^n
  get : ∀ i, i < n → Bit S (digit u i)

variable {u v : Num X}
theorem Has.more (h : Has S n u) (s : Steps S T a) : Has T n u :=
  ⟨h.bound,fun i hi => (h.get i hi).more s⟩

theorem Has.size (h : Has S n u) (e : ∀ x, u x < 2^m) : Has S m u := by
  refine ⟨e,fun i _ => ?_⟩
  by_cases hi : i < n
  · exact h.get i hi
  refine .inr ⟨False,funext fun x => ?_⟩
  have b := (h.bound x).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
  simp [digit,Nat.div_eq_of_lt b]

theorem Has.up (h : Has S n u) (e : n ≤ m) : Has S m u :=
  h.size fun x => (h.bound x).trans_le (Nat.pow_le_pow_right (by decide) e)

theorem Has.zero (S : Wires X) (n : ℕ) : Has S n (fun _ => 0) :=
  ⟨fun _ => Nat.two_pow_pos _,fun _ _ => fixed _ _⟩

theorem Has.const (S : Wires X) {k : ℕ} (h : k < 2^n) : Has S n (fun _ => k) :=
  ⟨fun _ => h,fun _ _ => fixed _ _⟩

theorem Has.empty (h : Has S 0 u) : u = fun _ => 0 :=
  funext fun x => by have := h.bound x; simp at this; assumption

theorem Has.first (h : Has S (n+1) u) : Bit S (low u) := by
  rw [show low u = digit u 0 by funext; simp [digit,low]]
  exact h.get 0 (Nat.succ_pos n)

theorem succ_digit (u : Num X) (i : ℕ) : digit u (i+1) = digit (half u) i := by
  funext; simp only [digit,half,Nat.div_div_eq_div_mul,pow_succ']

theorem Has.tail (h : Has S (n+1) u) : Has S n (half u) := by
  refine ⟨fun x => ?_,fun i hi => by rw [← succ_digit]; exact h.get _ (by omega)⟩
  have e := h.bound x
  rw [pow_succ] at e
  unfold half; omega

theorem join (h : Bit S (low u)) (k : Has S n (half u)) : Has S (n+1) u := by
  refine ⟨fun x => ?_,fun i hi => ?_⟩
  · have e := k.bound x
    unfold half at e; rw [pow_succ]; omega
  · cases i with
    | zero => rw [show digit u 0 = low u by funext; simp [digit,low]]; exact h
    | succ i => rw [succ_digit]; exact k.get _ (by omega)

theorem pack {z : Num X} (e : ∀ x, z x / 2 = u x) (h : Bit S (low z))
    (k : Has S n u) : Has S (n+1) z := by
  apply join h
  rw [show half z = u from funext e]
  exact k

theorem Has.double (h : Has S n u) : Has S (n+1) (fun x => 2*u x) :=
  pack (fun _ => by omega) (.inr ⟨False,by funext; simp [low]⟩) h

open Classical in
theorem mux (hp : Bit S p) (h : Has S n u) (k : Has S n v) :
    Makes S n (fun T => Has T n (fun x => if p x then u x else v x)) := by
  induction n generalizing u v with
  | zero => rw [h.empty,k.empty]; simp only [ite_self]; exact ⟨_,.nil,Has.zero _ _⟩
  | succ n ih =>
    obtain ⟨T,a,w⟩ := ih h.tail k.tail
    let z := fun x => if p x then u x else v x
    obtain ⟨U,b,g⟩ := gate (f := low z) (hp.more a) (h.first.more a) (k.first.more a)
      (by intro x y e f g; unfold z low at *; by_cases l : p x <;> simp [← e,l,f,g])
    exact ⟨_,a.seq b,pack (fun x => by split <;> rfl) g (w.more b)⟩

end DNF.Boolean
