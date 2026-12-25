import DNF.Implementations
import DNF.Machine

/-! Read out scalar programs from the learner. The joint program is
chosen before the responses. Specializing the answers gives a predictor
with only the bits of the fresh point as inputs. -/
noncomputable section
open Finset
namespace DNF

theorem Law.sequence_support {X Y : Type} {k : X → Law Y} {P : X → Y → Prop}
    (h : ∀ x, (k x).Supports (P x)) {n : ℕ} (a : Fin n → X) :
    (sequence k a).Supports (fun b => ∀ i, P (a i) (b i)) := by
  induction n with
  | zero => exact fun _ _ eq => eq _ fun i => Fin.elim0 i
  | succ n ih =>
    intro f g eq
    simp only [sequence,avg_bind,avg_map]
    apply h; intro x hx
    apply ih; intro b hb
    apply eq
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa using hb i

namespace Arithmetic
open Restriction
variable {n R q J N : ℕ}

def Digit (x : ℝ) := x = 0 ∨ x = 1 ∨ x = -1
def encode (x : ℝ) : ℚ := if x = 0 then 0 else if x = 1 then 1 else -1

theorem digit_program {I X : Type} (v : X → I → ℝ) {f : X → ℝ}
    (hv : ∀ x i, Digit (v x i)) (h : Build R (Set.range fun i x => v x i) f q) :
    Compiled (fun x i => encode (v x i)) (16*R) q f := by
  have e (x i) : (encode (v x i) : ℝ) = v x i := by
    rcases hv x i with a|a|a <;> norm_num [encode,a]
  apply Build.compile (R := R) _ _ le_rfl
  · intro i x
    rw [e]
    rcases hv x i with a|a
    · rw [a]; exact Fits.zero
    · exact Fits.sign a
  · simpa only [e] using h

def inputs (w : Word n) (i : Fin n) := event (w i = true)
theorem input_digit (w : Word n) (i : Fin n) : Digit (inputs w i) := by
  cases h : w i <;> simp [Digit,inputs,h]
def Predicts (R : ℕ) (h : Hyp (Word n)) :=
  Compiled (fun w i => encode (inputs w i)) (16*R) (R^106) h.val

namespace Plan
variable (P : Plan n)

abbrev Answers (t : Fin J → P.Seed) := ∀ i, P.Responses (t i)
abbrev Ports (t : Fin J → P.Seed) (N : ℕ) :=
  (Σ i : Fin J, Fin P.K × P.sites (t i)) ⊕ Fin N ⊕ Fin n

def load (t : Fin J → P.Seed) (r : P.Answers t) (b : Fin N → Bool) (z : Word n) :
    P.Ports t N → ℝ :=
  Sum.elim (fun i => (r i.1 i.2.1).val i.2.2) (Sum.elim (fun j => signOf (b j)) (inputs z))

theorem port_count (t : Fin J → P.Seed) :
    Fintype.card (P.Ports t N) ≤ P.calls J N + n := by
  simp only [Ports,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,calls,add_assoc]
  refine Nat.add_le_add_right ?_ _
  have h (i) : P.K * (P.sites (t i)).card ≤ Fintype.card P.Pos * P.K := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (card_univ.le))
  simpa using sum_le_card_nsmul univ (fun i => P.K*(P.sites (t i)).card)
    (Fintype.card P.Pos*P.K) (fun i _ => h i)

variable [NeZero J]

def Joint (R : ℕ) (t : Fin J → P.Seed) (u : Fin N → Word n) :=
  Compiled (fun (x : P.Answers t × (Fin N → Bool) × Word n) i =>
    encode (P.load t x.1 x.2.1 x.2.2 i)) (16*R) (R^106)
    (fun x => (P.result t u x.1 x.2.1).val x.2.2)

theorem joint (h : P.Certified R J N) :
    (P.draw.iid J).Supports (fun t => ∀ u : Fin N → Word n, P.Joint R t u) := by
  intro f g eq
  apply P.circuit h
  intro t ht
  apply eq; intro u
  let X := P.Answers t × (Fin N → Bool) × Word n
  let v (x : X) := P.load t x.1 x.2.1 x.2.2
  let S := Set.range fun j x => v x j
  have e := ht u (X := X) (S := S) Prod.fst (fun x => x.2.1) (fun x => x.2.2)
    (fun i j k => Small.source ⟨.inl ⟨i,j,k⟩,rfl⟩)
    (fun j => Small.source ⟨.inr (.inl j),rfl⟩) (fun j => Small.source ⟨.inr (.inr j),rfl⟩)
  refine digit_program v ?_ e
  rintro x (⟨i,j,k⟩|j|j)
  · exact .inr ((x.1 i j).property k)
  · change Digit (signOf (x.2.1 j)); cases x.2.1 j <;> simp [Digit,signOf]
  · exact input_digit _ _

theorem prediction (h : P.Certified R J N) (y : Score (Word n)) :
    (validate (P.run y) y J N).Supports (Predicts R) := by
  intro f g eq
  rw [batch]
  simp only [Law.avg_bind,Law.avg_map]
  apply P.circuit h
  intro t ht
  apply Law.congr; intro u
  have samples (a : P.Seed) : (P.sample y a).Supports
      (fun w => ∃ r, P.fit a (P.empirical a r) = w) := by
    rw [reads]
    intro f g e
    rw [Law.avg_map,Law.avg_map]
    exact Law.congr _ fun r => e _ ⟨r,rfl⟩
  apply Law.sequence_support samples
  intro hs hw
  choose r hr using hw
  apply Law.congr; intro z
  apply eq
  let a (j : Fin N) := (z j).1
  let b (j : Fin N) := (z j).2
  have e := ht a (S := Set.range fun i x => inputs x i) (fun _ => r) (fun _ => b) id
    (fun i j k => .lit _ (Fits.sign ((r i j).property k)))
    (fun j => .lit _ (Fits.sign (by cases b j <;> simp [signOf])))
    (fun i => Small.source ⟨i,rfl⟩)
  have k : P.result t a r b = DNF.select hs z := by
    unfold result
    rw [show (fun i => P.fit (t i) (P.empirical (t i) (r i))) = hs from funext hr]
  rw [← k]
  exact digit_program inputs input_digit e

end Plan

theorem Realizes.output {Y : Type} {μ : Y → Law (Hyp (Word n))} {label : Y → Score (Word n)}
    (h : Realizes R q label μ) (y : Y) : (μ y).Supports (Predicts R) := by
  obtain ⟨P,J,N,inst,h,_,_,e⟩ := h
  rw [← e y]
  exact P.prediction h _

end Arithmetic
end DNF
