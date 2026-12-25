import DNF.Work
import DNF.Regimes

/-! Main learning results, including the cost of every query address.
`RunsWithin` chooses a device before the oracle and the coin string.
The event in `Competitive` compares with the entire class at once. -/
noncomputable section
namespace DNF.Certified
open Restriction Circuit Results Cost Threshold Switch
variable {n s w d D : ℕ} {W ε δ : ℝ}

def AgnosticGuarantee (C : Pred n → Prop) (d w : ℕ) (ε δ : ℝ) :=
  let μ := fun y : Score (Word n) => Agnostic.algorithm d w y ε δ
  RunsWithin (agnQ n d w ε δ) (allowance n (agnE d w ε) δ) id μ ∧ Competitive C ε δ μ

theorem agnostic {C : Pred n → Prop} (hw : 2 ≤ w) (he : 0 < ε) (hd : 0 < δ)
    (h : AgnosticBound C d w ε δ) : AgnosticGuarantee C d w ε δ :=
  ⟨devices (Dynamic.agnostic n d hw he hd) h.2.1,h.2.2⟩

theorem dnf (n : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let U := Agnostic.U s ε
    AgnosticGuarantee (n := n) (Agnostic.Size s) 0 (U+2) ε δ ∧
    agnE 0 (U+2) ε * lg U ≤ coeff 0 3 * U * (lg U + Params.bits (1/ε)) :=
  (Results.dnf n hs he hu hd).imp_left (agnostic (by omega) he hd)

theorem width (n : ℕ) (hw : 1 ≤ w) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let U := w+Params.bits (1/ε)
    AgnosticGuarantee (n := n) (Simple w) 0 (U+2) ε δ ∧
    agnE 0 (U+2) ε * lg U ≤ coeff 0 3 * U * (lg U + Params.bits (1/ε)) :=
  (Results.width n hw he hu hd).imp_left (agnostic (by omega) he hd)

theorem agnostic_ac (n d : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let U := Agnostic.U s ε
    let w := Agnostic.wide d U
    AgnosticGuarantee (n := n) (Computes s (d+2)) d w ε δ ∧
    agnE d w ε * lg U ≤ coeff d (2048*(d+1)^2) * U^(d+1) * (lg U + Params.bits (1/ε)) := by
  have := Agnostic.wide_room d (Agnostic.U s ε)
  exact (Results.agnostic_ac n d hs he hu hd).imp_left (agnostic (by omega) he hd)

def RealizableGuarantee (C : Hyp (Word n) → Prop) (q E : ℕ) (ε δ : ℝ)
    (μ : Hyp (Word n) → Law (Hyp (Word n))) :=
  RunsWithin q (allowance n E δ) label μ ∧ ∀ Y, C Y →
    (μ Y).prob (fun h => ε < risk Y.val h.val) ≤ δ

theorem trade (n s d : ℕ) (lo : 2 ≤ D) (hi : D ≤ residualDepth (positions s (d+2)))
    (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let m := positions s (d+2)
    let q := tradeQ n m d D W ε δ
    RealizableGuarantee (fun Y => Nonempty (MarginCircuit Y s (d+2) W)) q
      (tradeE m d D W ε) ε δ (fun Y => train (reconstruction n m d D W ε) Y ε δ) ∧
    q ≤ Arithmetic.bound n (blocks m d D * amt m d D W ε) δ := by
  obtain ⟨h,q⟩ := Results.trade n s d lo hi hw he hu hd
  refine ⟨⟨devices (Dynamic.trade n _ d lo hw he hu hd) ?_,h.2⟩,q⟩
  exact Cost.grow q (by dsimp only [tradeE,Cost.charge]; omega)

theorem threshold (n s d : ℕ) (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let m := positions s (d+2)
    let b := beta m (d+1)
    let q := fastQ n b d W ε δ
    let E := b*precision b d W ε
    RealizableGuarantee (fun Y => Nonempty (MarginCircuit Y s (d+2) W)) q E ε δ
      (fun Y => train (fast n m d W ε) Y ε δ) ∧
    q ≤ Arithmetic.bound n E δ ∧ precision b d W ε ≤ 14+d+Params.bits (2*b*W/ε) := by
  obtain ⟨h,q,p⟩ := Results.threshold n s d hw he hu hd
  exact ⟨⟨devices (Dynamic.threshold n _ d hw he hu hd) q,h.2⟩,q,p⟩

theorem main (n d : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let c := Realizable.costs s d ε
    let E := min c.1 c.2
    let u := Agnostic.U s ε
    let l := L s
    RealizableGuarantee (fun Y => ∃ f, Computes s (d+3) f ∧ Y = Agnostic.sign f)
      (mainQ n s d ε δ) E ε δ (fun Y : Hyp (Word n) => Realizable.algorithm s d Y ε δ) ∧
    mainQ n s d ε δ ≤ Arithmetic.bound n E δ ∧
    E ≤ G d*l^(d+1)*(T d*u) ∧
    ∃ z : ℕ, z^8 ≤ (2^72)^8 * A d*l ∧
      E*lg l ≤ B d*l^(d+1)*(T d*u) + z*(T d*u)*(80*(T d+2)*lg u)*lg l := by
  obtain ⟨h,q,p⟩ := Results.main n d hs he hu hd
  exact ⟨⟨devices (Dynamic.main n s d he hu hd) q,h.2⟩,q,p⟩

end DNF.Certified
