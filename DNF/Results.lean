import DNF.Prediction

/-! The learning theorems with explicit bounds. Quantification order:
after the public parameters are fixed, choose a single protocol for all
oracles. Its joint program has inputs for labels and a fresh point. -/
noncomputable section
namespace DNF
open Restriction

theorem disagreement {X : Type} [Fintype X] [Nonempty X] (y : Score X) (h : Hyp X) :
    (examples y).prob (fun z => h.val z.1 ≠ signOf z.2) = risk y.val h.val := by
  rw [← risk_identity,Law.prob]
  apply Law.congr
  rintro ⟨x,b⟩
  rcases h.property x with e|e <;> cases b <;> norm_num [e,signOf,loss]

namespace Results
open Arithmetic Cost Circuit Threshold Switch
variable {n s w D d : ℕ} {W ε δ : ℝ}

def Competitive (C : Pred n → Prop) (ε δ : ℝ)
    (μ : Score (Word n) → Law (Hyp (Word n))) :=
  ∀ y, (μ y).prob (fun h => ∃ f, C f ∧ risk y.val (signed f)+ε < risk y.val h.val) ≤ δ

def AgnosticBound (C : Pred n → Prop) (d w : ℕ) (ε δ : ℝ) :=
  let μ := fun y : Score (Word n) => Agnostic.algorithm d w y ε δ
  let R := bound n (agnE d w ε) δ
  Realizes R (agnQ n d w ε δ) id μ ∧ agnQ n d w ε δ ≤ R ∧ Competitive C ε δ μ

theorem for_class {C : Pred n → Prop} (hw : 2 ≤ w) (he : 0 < ε) (hd : 0 < δ)
    (risk : Competitive C ε δ (fun y => Agnostic.algorithm d w y ε δ)) :
    AgnosticBound C d w ε δ :=
  ⟨Arithmetic.agnostic n d hw he hd,(Cost.agnostic n d hw he hd).1,risk⟩

theorem dnf (n : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let U := Agnostic.U s ε
    AgnosticBound (n := n) (Agnostic.Size s) 0 (U+2) ε δ ∧
    agnE 0 (U+2) ε * lg U ≤ coeff 0 3 * U * (lg U + Params.bits (1/ε)) := by
  obtain ⟨a,b,c⟩ := size_bits hs he hu
  exact ⟨for_class (by omega) he hd (fun y => Agnostic.dnf_opt s y he hu hd),
    (Cost.dnf n (a.trans b) he hd c).2⟩

theorem width (n : ℕ) (hw : 1 ≤ w) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let U := w+Params.bits (1/ε)
    AgnosticBound (n := n) (Simple w) 0 (U+2) ε δ ∧
    agnE 0 (U+2) ε * lg U ≤ coeff 0 3 * U * (lg U + Params.bits (1/ε)) :=
  ⟨for_class (by omega) he hd (fun y => Agnostic.width_opt w y he hu hd),
    (Cost.dnf n (show 1 ≤ w+Params.bits (1/ε) by omega) he hd (Nat.le_add_left _ _)).2⟩

theorem agnostic_ac (n d : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let U := Agnostic.U s ε
    let w := Agnostic.wide d U
    AgnosticBound (n := n) (Computes s (d+2)) d w ε δ ∧
    agnE d w ε * lg U ≤ coeff d (2048*(d+1)^2) * U^(d+1) * (lg U + Params.bits (1/ε)) := by
  have := Agnostic.wide_room d (Agnostic.U s ε)
  exact ⟨for_class (by omega) he hd (fun y => Agnostic.circuit_opt d hs y he hu hd),
    (Cost.agnostic_ac n d hs he hu hd).2⟩

def RealizableBound (C : Hyp (Word n) → Prop) (q E : ℕ) (ε δ : ℝ)
    (μ : Hyp (Word n) → Law (Hyp (Word n))) :=
  Realizes (bound n E δ) q label μ ∧
  ∀ Y, C Y → (μ Y).prob (fun h => ε < risk Y.val h.val) ≤ δ

theorem trade (n s d : ℕ) (lo : 2 ≤ D) (hi : D ≤ residualDepth (positions s (d+2)))
    (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let m := positions s (d+2)
    let q := tradeQ n m d D W ε δ
    RealizableBound (fun Y => Nonempty (MarginCircuit Y s (d+2) W)) q
      (tradeE m d D W ε) ε δ (fun Y => train (reconstruction n m d D W ε) Y ε δ) ∧
    q ≤ bound n (blocks m d D * amt m d D W ε) δ :=
  ⟨⟨Arithmetic.trade n _ d lo hw he hu hd,fun _ ⟨H⟩ => trade_circuit H he hd lo hi⟩,
    (Cost.trade n _ d lo hw he hu hd).1⟩

theorem threshold (n s d : ℕ) (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let m := positions s (d+2)
    let b := beta m (d+1)
    let q := fastQ n b d W ε δ
    let E := b*precision b d W ε
    RealizableBound (fun Y => Nonempty (MarginCircuit Y s (d+2) W)) q E ε δ
      (fun Y => train (fast n m d W ε) Y ε δ) ∧
    q ≤ bound n E δ ∧ precision b d W ε ≤ 14+d+Params.bits (2*b*W/ε) :=
  ⟨⟨Arithmetic.threshold n _ d hw he hu hd,fun _ ⟨H⟩ => threshold_circuit H he hd⟩,
    Cost.threshold n d (NeZero.pos (beta (positions s (d+2)) (d+1))) hw he hu hd⟩

theorem main (n d : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let c := Realizable.costs s d ε
    let E := min c.1 c.2
    let u := Agnostic.U s ε
    let l := L s
    RealizableBound (fun Y => ∃ f, Computes s (d+3) f ∧ Y = Agnostic.sign f)
      (mainQ n s d ε δ) E ε δ (fun Y : Hyp (Word n) => Realizable.algorithm s d Y ε δ) ∧
    mainQ n s d ε δ ≤ bound n E δ ∧
    E ≤ G d*l^(d+1)*(T d*u) ∧
    ∃ z : ℕ, z^8 ≤ (2^72)^8 * A d*l ∧
      E*lg l ≤ B d*l^(d+1)*(T d*u) + z*(T d*u)*(80*(T d+2)*lg u)*lg l :=
  ⟨⟨Arithmetic.main n s d he hu hd,by
    rintro _ ⟨f,hf,rfl⟩
    exact Realizable.main hf he hd⟩,main_queries n d he hu hd s,minimum d hs he hu⟩

end Results
end DNF
