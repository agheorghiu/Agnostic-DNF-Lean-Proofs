import DNF.BitCost
import DNF.ParityProgram

/-! Boolean cost of the actual validated predictors. The first group of
input bits gives the training and validation labels, the last group gives
the point to be classified. The circuit is chosen before either group. -/
noncomputable section
open Finset
namespace DNF.Boolean
open Restriction
variable {X I : Type} {n J N R d a m : ℕ} {v : X → I → ℝ}

def sources (v : X → I → ℝ) : Wires X := Set.range (fun i x => v x i = 1)
def binary (v : X → I → ℝ) :=
  ∀ i, Sign (fun x => v x i) ∨ ∀ x, v x i = 0 ∨ v x i = 1

theorem prepare (hv : binary v) (s : Finset I) (m : ℕ) :
    Makes (sources v) (s.card * (3*(m+1))) (fun T => ∀ i ∈ s,
      Holds T (m+1) (fun x => Arithmetic.encode (v x i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Steps.nil.pad (Nat.zero_le _),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,t,l⟩ := ih
    have input : Bit T (fun x => v x i = 1) := .inl (t.keep ⟨i,rfl⟩)
    have e : Makes T (3*(m+1)) (fun U => Holds U (m+1)
        (fun x => Arithmetic.encode (v x i))) := by
      rcases hv i with h|h
      · have eq : (fun x => Arithmetic.encode (v x i)) =
            fun x => if v x i = 1 then (1:ℚ) else -1 := by
          funext x; rcases h x with z|z <;> norm_num [Arithmetic.encode,z]
        rw [eq]; exact choose input (one _ m) (one _ m).neg
      · have eq : (fun x => Arithmetic.encode (v x i)) =
            fun x => if v x i = 1 then (1:ℚ) else 0 := by
          funext x; rcases h x with z|z <;> norm_num [Arithmetic.encode,z]
        rw [eq]; exact choose input (one _ m) (zero _ m)
    obtain ⟨_,u,r⟩ := e
    rw [card_insert_of_not_mem hi,add_mul,one_mul]
    refine ⟨_,t.seq u,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|k
    · exact r
    · exact (l j k).more u

def size (m d a : ℕ) := m * (3*(Arithmetic.width d a+1)) + gates d a

theorem classifier [Fintype I] {f : X → ℝ} (hf : Sign f) (hv : binary v)
    (count : Fintype.card I ≤ m)
    (h : Arithmetic.Compiled (fun x i => Arithmetic.encode (v x i)) d a f) :
    Makes (sources v) (size m d a) (fun T => Bit T (fun x => f x = 1)) := by
  obtain ⟨_,s,w⟩ := prepare hv univ (Arithmetic.width d a)
  obtain ⟨_,t,q,e,ok⟩ := compile h (fun i => w i (mem_univ _))
  rw [card_univ] at s
  refine ⟨_,(s.seq t).pad (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _),?_⟩
  have eq : (fun x => f x = 1) = low (fun x => plus (q x)) := by
    funext x
    rcases hf x with z|z
    · have b : q x = 1 := by exact_mod_cast (e x).trans z
      norm_num [low,plus,b,z]
    · have b : q x = -1 := by exact_mod_cast (e x).trans z
      norm_num [low,plus,b,z,Rat.num_neg_eq_neg_num]
      decide
  rw [eq]
  exact ok.p.first

def Predictor (R : ℕ) (h : Hyp (Word n)) :=
  Makes (Set.range fun i (w : Word n) => w i = true) (size n (16*R) (R^106))
    (fun T => Bit T (fun x => h.val x = 1))

theorem input (x : Word n) (i : Fin n) :
    Arithmetic.inputs x i = 0 ∨ Arithmetic.inputs x i = 1 := by
  cases e : x i <;> simp [Arithmetic.inputs,e]

theorem prediction {h : Hyp (Word n)} (p : Arithmetic.Predicts R h) : Predictor R h := by
  have eq : sources (Arithmetic.inputs (n := n)) = Set.range (fun i (w : Word n) => w i = true) := by
    apply congrArg Set.range
    funext i w; cases e : w i <;> simp [Arithmetic.inputs,e]
  rw [Predictor,← eq]
  exact classifier h.property (fun i => .inr fun x => input x i) (by simp) p

end DNF.Boolean

namespace DNF.Arithmetic
open Restriction
variable {n J N R q : ℕ}

theorem Realizes.predictor {Y : Type} {μ : Y → Law (Hyp (Word n))} {label : Y → Score (Word n)}
    (h : Realizes R q label μ) (y : Y) : (μ y).Supports (Boolean.Predictor R) :=
  fun f g e => h.output y f g fun _ p => e _ (Boolean.prediction p)

namespace Plan
variable (P : Plan n) [NeZero J]

abbrev Raw (t : Fin J → P.Seed) (N : ℕ) := P.Answers t × (Fin N → Bool) × Word n
def ports (t : Fin J → P.Seed) (x : P.Raw t N) := P.load t x.1 x.2.1 x.2.2

theorem boolean (h : P.Certified R J N) :
    (P.draw.iid J).Supports (fun t => ∀ u : Fin N → Word n,
      Boolean.Makes (Boolean.sources (P.ports (N := N) t))
        (Boolean.size (P.calls J N+n) (16*R) (R^106))
        (fun T => Boolean.Bit T (fun x => (P.result t u x.1 x.2.1).val x.2.2 = 1))) := by
  intro f g e
  apply P.joint h
  intro t ht
  apply e
  intro u
  refine Boolean.classifier (fun x => (P.result t u x.1 x.2.1).property x.2.2)
    ?_ (P.port_count t) (ht u)
  rintro (⟨i,j,k⟩|j|j)
  · exact .inl fun x => (x.1 i j).property k
  · left; intro x
    change signOf (x.2.1 j) = 1 ∨ signOf (x.2.1 j) = -1
    cases x.2.1 j <;> simp [signOf]
  · exact .inr fun x => Boolean.input x.2.2 j

end Plan
end DNF.Arithmetic

namespace DNF.Parity
open Restriction
variable {n r : ℕ} {ε δ : ℝ}

theorem boolean (signed : Bool) (he : 0 < ε) (hd : 0 < δ)
    (t : Fin (Threshold.trials δ) → Tapes n r ε) (u : Fin (tests n r ε δ) → Word n) :
    let R := base n r ε δ
    let I := Data t (repeats ε) (tests n r ε δ)
    Boolean.Makes (Boolean.sources (fun x : I => load x))
      (Boolean.size (batchSize n r ε δ+n) (16*R) (R^70))
      (fun T => Boolean.Bit T (fun x => (result signed t u x).val x.2.2 = 1)) := by
  refine Boolean.classifier (fun x => (result signed t u x).property x.2.2) ?_ (ports t)
    (joint (budget n r he hd) signed t u)
  rintro (⟨i,j,k⟩|j|j)
  · exact .inl fun x => (x.1 i j).property k
  · left; intro x
    change signOf (x.2.1 j) = 1 ∨ signOf (x.2.1 j) = -1
    cases x.2.1 j <;> simp [signOf]
  · exact .inr fun x => Boolean.input x.2.2 j

end DNF.Parity
