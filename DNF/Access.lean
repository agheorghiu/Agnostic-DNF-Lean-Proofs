import DNF.DrawBounds
import DNF.ValueAccess
import DNF.Device

/-! Standalone nonadaptive value access. The same address circuits work
on every coin string. One rational program per output works on all coin
strings, answer arrays of the given precision, and prediction inputs.
`Compiled.storage` and `Boolean.compile` give storage and bit costs. -/
noncomputable section
namespace DNF.Access
open Arithmetic Restriction
variable {U I O : Type} {n R a d b m : ℕ}

abbrev Data (n R d : ℕ) (I : Type) := Word (R^17) × packet d I × Word n

def bit (u : Bool) : ℚ := if u then 1 else 0

def ports (x : Data n R d I) : Fin (R^17) ⊕ I ⊕ Fin n → ℚ :=
  Sum.elim (bit ∘ x.1) (Sum.elim x.2.1.val (bit ∘ x.2.2))

theorem bit_cast (u : Bool) : (bit u : ℝ) = event (u = true) := by
  cases u <;> simp [bit]

def Implemented (R : ℕ) (μ : Law U) (site : U → I → Word n)
    (F : U → (I → ℝ) → Word n → O → ℝ) :=
  (∀ i f, μ.avg (fun t => f (site t i)) = (uniform _).avg f) ∧
  ∃ s : Word (R^17) → U, (uniform _).map s = μ ∧
    (∀ i j, ∃ p : Boolean.Netlist (Fin (R^17)) (Dynamic.gates n 0 R),
      ∀ z, p.eval z = site (s z) i j) ∧
    ∀ d o, Compiled (ports (n := n) (R := R) (d := d) (I := I)) (16*R+d) (R^81)
      (fun x => F (s x.1) (fun i => x.2.1.val i) x.2.2 o)

variable [hr : Fact (4 ≤ R)]

theorem implement {μ : Law U} {site : U → I → Word n}
    {F : U → (I → ℝ) → Word n → O → ℝ} {P : Dynamic.Test U}
    (h : Dynamic.Draw R (R^a) μ P) (ha : a ≤ 17)
    (marg : ∀ i f, μ.avg (fun t => f (site t i)) = (uniform _).avg f)
    (addr : ∀ {X : Type} {S : Set (X → ℝ)} {u : X → U}, P S u →
      ∀ i, Bits S R 19 (fun x => site (u x) i))
    (compute : ∀ {X : Type} {S : Set (X → ℝ)} {u : X → U}, P S u →
      ∀ (v : X → I → ℝ) (z : X → Word n), (∀ i, Small S R 0 (fun x => v x i)) →
      Bits S R 0 z → ∀ o, Small S R 81 (fun x => F (u x) (v x) (z x) o)) :
    Implemented R μ site F := by
  obtain ⟨s,eq,p⟩ := h.up (Nat.pow_le_pow_right (by have := hr.out; omega) ha)
  refine ⟨marg,s,eq,?_,?_⟩
  · intro i j
    have z : Bits (Set.range fun i (x : Word (R^17)) => inputs x i) R 0 id :=
      fun i => Small.source ⟨i,rfl⟩
    exact Dynamic.addressBit (addr (p id z) i j) n 0
  intro d o
  let X := Data n R d I
  let S := Set.range fun i (x : X) => (ports x i : ℝ)
  have coins : Bits S R 0 (fun x : X => x.1) :=
    fun i => Small.source ⟨.inl i,funext fun _ => bit_cast _⟩
  have data (i : I) : Small S R 0 (fun x : X => (x.2.1.val i : ℝ)) :=
    Small.source ⟨.inr (.inl i),rfl⟩
  have point : Bits S R 0 (fun x : X => x.2.2) :=
    fun i => Small.source ⟨.inr (.inr i),funext fun _ => bit_cast _⟩
  apply Build.compile (R := R) _ (compute (p _ coins) _ _ data point o) (Nat.le_add_right _ _)
  rintro (i|i|i) x
  · simp only [ports,Sum.elim_inl,Function.comp_apply,bit_cast]; exact Fits.indicator _
  · exact (x.2.1.property i).fits.up (Nat.le_add_left _ _)
  · simp only [ports,Sum.elim_inr,Function.comp_apply,bit_cast]; exact Fits.indicator _

def LineProgram (R : ℕ) (A : Algorithm n) :=
  Implemented R A.tape Line.site (fun l v z (_ : Unit) => l.eval v z)

theorem line {A : Algorithm n} (h : Dynamic.Draw R (R^9) A.tape (Dynamic.LineCost R)) :
    LineProgram R A :=
  implement h (by decide) A.uniform
    (fun p i => Dynamic.grow (p.sites i) (by decide))
    (fun p v z hv hz _ =>
      (p.eval (Set.Subset.refl _) v z hv (Dynamic.grow hz (by decide))).up (by decide))

variable [NeZero b] [NeZero m]

def GridProgram (R b m : ℕ) [NeZero b] [NeZero m] (A : Algorithm n) :=
  Implemented R (Color.tapes A.tape b m) (Color.site A.tape)
    (fun t v z (_ : Unit) => Color.calcGrid A.tape t v z)

theorem grid {A : Algorithm n} (h : Dynamic.Prepared A b m R) : GridProgram R b m A :=
  implement h.sampling (by decide) A.accesses (fun p => p.sites)
    (fun p v z hv hz _ => p.compute (Set.Subset.refl _) v z hv (Dynamic.grow hz (by decide)))

end DNF.Access
