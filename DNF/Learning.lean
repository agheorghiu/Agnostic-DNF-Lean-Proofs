import DNF.Widths
import DNF.Threshold

/-! The learning statements on AND/OR circuits with direct literal inputs.
The free natural number `d` in each statement counts the depth in excess
of its minimum (two for a child, three for a realizable target). -/
noncomputable section
open Finset
namespace DNF
open Circuit Restriction Params Switch Threshold
variable {n s d D : ℕ} {Y : Hyp (Word n)} {f : Pred n} {W ε δ : ℝ}

/-- Includes an arbitrary constant term, charged to the same budget. -/
structure MarginCircuit (Y : Hyp (Word n)) (s h : ℕ) (W : ℝ) where
  size : ℕ
  a : Option (Fin size) → ℝ
  child : Fin size → Pred n
  small : ∀ i, Computes s h (child i)
  bound : budget a ≤ W
  margin : ∀ x, 1 ≤ Y.val x * linear a (fun i => bit (i.elim (fun _ => True) child)) x

theorem space (s h : ℕ) : 1 ≤ positions s h ∧ 2*s ≤ positions s h :=
  have := enough s h
  ⟨by omega,by omega⟩

theorem wide_enough (s h : ℕ) : 2 ≤ residualDepth (positions s h) := by
  have h1 : 2 ≤ positions s h := by
    unfold positions
    have : 1 ≤ (h+1)*(s+1)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have h2 : 2*positions s h ≤ 2^residualDepth (positions s h) := Nat.le_pow_clog (by decide) _
  by_contra! h0
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show residualDepth (positions s h) ≤ 1 by omega)
  omega

def MarginCircuit.convert (H : MarginCircuit Y s (d+2) W) :
    Separator Y (positions s (d+2)) d W where
  I := Option (Fin H.size)
  a := H.a
  g i := i.elim (fun _ => True) H.child
  child := by
    rintro (_|i)
    · simpa using const_layer (n := n) (d := d+1) (space s (d+2)).1 true
    · exact layered (H.small i) (space _ _).2
  bound := H.bound
  margin := H.margin

theorem many_circuit (hf : Computes s (d+2) f) :
    let m := positions s (d+2)
    Before (Params.rate (beta m d)) (residualDepth m) (bit f) (2*factor m^(d+1)) 0 := by
  dsimp only
  rw [stages]
  exact many (space _ _).1 le_rfl (Params.small 1) (Params.small _) (layered hf (space _ _).2)

theorem weighted_circuit (hf : Computes s (d+2) f) :
    let m := positions s (d+2)
    ((Params.rate (beta m (d+1))).coin n).avg
      (fun r => Spectrum.norm (bit f ∘ complete r)) ≤ K d := by
  dsimp only
  rw [stages]
  exact Spectrum.weighted (space _ _).1 le_rfl (Params.small 1) (Params.small _)
    (layered hf (space _ _).2)

theorem trade_circuit (H : MarginCircuit Y s (d+2) W) (he : 0 < ε) (hd : 0 < δ)
    (lo : 2 ≤ D) (hi : D ≤ residualDepth (positions s (d+2))) :
    (train (reconstruction n (positions s (d+2)) d D W ε) Y ε δ).prob
      (fun h => ε < risk Y.val h.val) ≤ δ :=
  trade (space _ _).1 lo hi H.convert he hd

theorem threshold_circuit (H : MarginCircuit Y s (d+2) W) (he : 0 < ε) (hd : 0 < δ) :
    (train (fast n (positions s (d+2)) d W ε) Y ε δ).prob
      (fun h => ε < risk Y.val h.val) ≤ δ :=
  threshold (space _ _).1 H.convert he hd

namespace Realizable

def costs (s d : ℕ) (ε : ℝ) :=
  let m := positions s (d+2)
  let D := width (residualDepth m)
  let u := amt m d D (2*s+3) ε
  let k := Description.lengthBound D u
  let b := beta m (d+1)
  (blocks m d D * u + k * Nat.clog 2 (2*k), b * precision b d (2*s+3) ε)

def algorithm (s d : ℕ) (Y : Hyp (Word n)) (ε δ : ℝ) :=
  let m := positions s (d+2)
  let D := width (residualDepth m)
  let c := costs s d ε
  train (if c.1 ≤ c.2 then reconstruction n m d D (2*s+3) ε
    else fast n m d (2*s+3) ε) Y ε δ

/-- Either cost choice is valid. The choice uses only the input parameters. -/
theorem main (hf : Computes s (d+3) f) (he : 0 < ε) (hd : 0 < δ) :
    (algorithm s d (Agnostic.sign f) ε δ).prob
      (fun h => ε < risk (signed f) h.val) ≤ δ := by
  obtain ⟨H⟩ := top hf (space s (d+2)).2
  have hw := width_range (wide_enough s (d+2))
  unfold algorithm
  dsimp only
  split
  · exact trade (space _ _).1 hw.1 hw.2 H he hd
  · exact threshold (space _ _).1 H he hd

end Realizable

namespace Agnostic

/-- A comparison with each fixed member implies one simultaneous event
because there are finitely many Boolean functions on the input space. -/
theorem optimal (y : Score (Word n)) (μ : Law (Hyp (Word n))) (C : Pred n → Prop)
    (hd : 0 ≤ δ) (h : ∀ f, C f →
      μ.prob (fun z => risk y.val (signed f)+ε < risk y.val z.val) ≤ δ) :
    μ.prob (fun z => ∃ f, C f ∧ risk y.val (signed f)+ε < risk y.val z.val) ≤ δ := by
  classical
  let S := univ.filter C
  by_cases e : S.Nonempty
  · obtain ⟨f,hf,m⟩ := exists_min_image S (fun f => risk y.val (signed f)) e
    refine le_trans ?_ (h f (mem_filter.mp hf).2)
    apply Law.prob_mono
    rintro z ⟨g,hg,lt⟩
    exact lt_of_le_of_lt (add_le_add_right (m g (mem_filter.mpr ⟨mem_univ _,hg⟩)) _) lt
  · have a (f) (hf : C f) := e ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
    simpa [Law.prob,Law.const,show ∀ f, ¬C f from a] using hd

theorem dnf_opt (s : ℕ) (y : Score (Word n)) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    (algorithm 0 (U s ε+2) y ε δ).prob
      (fun z => ∃ f, Size s f ∧ risk y.val (signed f)+ε < risk y.val z.val) ≤ δ :=
  optimal y _ _ hd.le fun _ hf => dnf hf y he hu hd

theorem width_opt (w : ℕ) (y : Score (Word n)) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    (algorithm 0 (w+bits (1/ε)+2) y ε δ).prob
      (fun z => ∃ f, Simple w f ∧ risk y.val (signed f)+ε < risk y.val z.val) ≤ δ := by
  apply optimal y _ _ hd.le
  rintro f ⟨a,C,l,e⟩
  exact simple (by omega) ⟨a,C,fun t ht => (l t ht).trans (by omega),e⟩ y he hu hd

theorem circuit_opt (d : ℕ) (hs : 1 ≤ s) (y : Score (Word n)) (he : 0 < ε)
    (hu : ε ≤ 1) (hd : 0 < δ) :
    (algorithm d (wide d (U s ε)) y ε δ).prob
      (fun z => ∃ f, Computes s (d+2) f ∧ risk y.val (signed f)+ε < risk y.val z.val) ≤ δ :=
  optimal y _ _ hd.le fun _ hf => agnostic_ac hs hf y he hu hd

end Agnostic
end DNF
