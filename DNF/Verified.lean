import DNF.EmitProgram
import DNF.Stored

/-! Direct guarantees for the executable learners at rational parameters.
`Access` relates the two cost models via equality of laws. It makes no
assumption that the two implementations use the same encoding of a seed. -/
noncomputable section
namespace DNF.Verified
open Restriction Circuit Switch Cost Run
variable {Y : Type} {n q E t s w d D : ℕ} {ε δ W : ℚ} {p : Program}

def Access (p : Program) (q t : ℕ) (label : Y → Score (Word n)) :=
  let a := p.execute n
  p.Valid ∧ a.coins + p.visits n ≤ t ∧ a.queries = q ∧
    (∀ i f, (uniform _).avg (fun z => f ((a.prepare z).1 i)) = (uniform _).avg f) ∧
    RunsWithin q t label (a.train ∘ label) ∧ ∀ h : p.Valid, p.Delivered n h t

theorem access {lab : Y → Score (Word n)} {μ : Y → Law (Hyp (Word n))}
    (valid : p.Valid) (cost : (p.execute n).coins + p.visits n ≤ t)
    (ok : (p.execute n).Correct q lab μ) (dev : RunsWithin q t lab μ)
    (out : p.Delivered n valid t) :
    Access p q t lab := by
  refine ⟨valid,cost,ok.1,ok.2.1,?_,fun _ => out⟩
  rw [show (p.execute n).train ∘ lab = μ from funext ok.2.2]
  exact dev

/-- Run the instrumented implementation on any transcript, even one
with zero probability for the given oracle. -/
theorem Access.measured {lab : Y → Score (Word n)} (h : Access p q t lab) :
    let d := p.execute n
    let a := p.meter n h.1
    ∀ z r x, (a.prepare z).value.1 = (d.prepare z).1 ∧
      (((a.prepare z).value.2 r).value x).value = (d.prepare z).2 r x ∧
      d.coins + ((a.prepare z).visits + ((a.prepare z).value.2 r).visits +
        (((a.prepare z).value.2 r).value x).visits) ≤ t := by
  intro d a z r x
  exact ⟨a.sites z,a.correct z r x,(Nat.add_le_add_left (a.limit z r x) _).trans h.2.1⟩

/-- A finite Boolean implementation samples exactly the same law on
whole hypotheses. The probe bound includes sequential reads. -/
theorem Access.stored {lab : Y → Score (Word n)} (h : Access p q t lab) :
    ∃ a g, work n q a g ≤ t ∧ ∃ d : Stored.Image n q a g,
      (∀ i f, (uniform _).avg (fun z => f (d.points z i)) = (uniform _).avg f) ∧
      (∀ y, d.train (lab y) = (p.execute n).train (lab y)) ∧
      ∀ z r x, d.probes z r x ≤ t^2 :=
  h.2.2.2.2.1.stored

/-- Executable code generation, with the same seed and replies as the
learner. The emitted rational circuit has no further oracle calls. -/
theorem Access.emitted {lab : Y → Score (Word n)} (h : Access p q t lab) :
    p.Delivered n h.1 t := h.2.2.2.2.2 h.1

def Competitive (p : Program) (C : Pred n → Prop) (q E : ℕ) (ε δ : ℝ) :=
  Access p q (allowance n E δ) (id : Score (Word n) → _) ∧
    Results.Competitive C ε δ (p.execute n).train

theorem agnostic {C : Pred n → Prop} (hw : 2 ≤ w) (he : 0 < (ε:ℝ)) (hd : 0 < (δ:ℝ))
    (h : Certified.AgnosticGuarantee C d w ε δ) :
    Competitive (Program.agnostic d w ε δ) C (agnQ n d w ε δ) (agnE d w ε) ε δ := by
  have ok := Run.agnostic_eq n d w ε δ
  have size := Program.agnostic_bound n d hw he hd
  refine ⟨access (Program.valid_agnostic ..) size.allowance ok h.1 (Program.delivery _ size),fun y => ?_⟩
  rw [show (Program.execute n (Program.agnostic d w ε δ)).train y =
    Agnostic.algorithm d w y ε δ from ok.2.2 y]
  exact h.2 y

theorem dnf (n : ℕ) (hs : 1 ≤ s) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    let u := Agnostic.U s ε
    Competitive (n := n) (Program.agnostic 0 (Schedule.U s ε+2) ε δ) (Agnostic.Size s)
      (agnQ n 0 (u+2) ε δ) (agnE 0 (u+2) ε) ε δ := by
  rw [Schedule.U_eq]
  exact agnostic (by omega) he hd (Certified.dnf n hs he hu hd).1

theorem width (n : ℕ) (hw : 1 ≤ w) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    let u := w+Params.bits (1/ε)
    Competitive (n := n) (Program.agnostic 0 (w+Schedule.bits (1/ε)+2) ε δ) (Simple w)
      (agnQ n 0 (u+2) ε δ) (agnE 0 (u+2) ε) ε δ := by
  rw [Schedule.bits_eq,Rat.cast_div,Rat.cast_one]
  exact agnostic (by omega) he hd (Certified.width n hw he hu hd).1

theorem agnostic_ac (n d : ℕ) (hs : 1 ≤ s) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1)
    (hd : 0 < (δ:ℝ)) :
    let w := Agnostic.wide d (Agnostic.U s ε)
    Competitive (n := n) (Program.agnostic d (Agnostic.wide d (Schedule.U s ε)) ε δ)
      (Computes s (d+2))
      (agnQ n d w ε δ) (agnE d w ε) ε δ := by
  rw [Schedule.U_eq]
  have := Agnostic.wide_room d (Agnostic.U s ε)
  exact agnostic (by omega) he hd (Certified.agnostic_ac n d hs he hu hd).1

def Learns (p : Program) (C : Hyp (Word n) → Prop) (q E : ℕ) (ε δ : ℝ) :=
  Access p q (allowance n E δ) (Threshold.label (n := n)) ∧ ∀ Y, C Y →
    ((p.execute n).train (Threshold.label Y)).prob (fun h => ε < risk Y.val h.val) ≤ δ

theorem learns {C : Hyp (Word n) → Prop} {μ : Hyp (Word n) → Law (Hyp (Word n))}
    (valid : p.Valid) (cost : Program.Budget n (Arithmetic.bound n E δ) p)
    (ok : (p.execute n).Correct q Threshold.label μ)
    (h : Certified.RealizableGuarantee C q E ε δ μ) : Learns p C q E ε δ := by
  refine ⟨access valid cost.allowance ok h.1 (Program.delivery _ cost),fun Y hY => ?_⟩
  rw [ok.2.2]
  exact h.2 Y hY

theorem trade (n s d : ℕ) (lo : 2 ≤ D) (hi : D ≤ residualDepth (positions s (d+2)))
    (hw : 1 ≤ (W:ℝ)) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    let m := positions s (d+2)
    Learns (Program.trade m d D W ε δ) (n := n) (fun Y => Nonempty (MarginCircuit Y s (d+2) W))
      (tradeQ n m d D W ε δ) (tradeE m d D W ε) ε δ :=
  learns (Program.valid_trade ..) (Program.trade_bound n _ d lo hw he hu hd)
    (Run.trade_eq ..) (Certified.trade n s d lo hi hw he hu hd).1

theorem threshold (n s d : ℕ) (hw : 1 ≤ (W:ℝ)) (he : 0 < (ε:ℝ))
    (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    let m := positions s (d+2)
    let b := Threshold.beta m (d+1)
    Learns (Program.threshold m d W ε δ) (n := n) (fun Y => Nonempty (MarginCircuit Y s (d+2) W))
      (fastQ n b d W ε δ) (b*Threshold.precision b d W ε) ε δ :=
  learns (Program.valid_threshold ..) (Program.threshold_bound n _ d hw he hu hd)
    (Run.threshold_eq ..) (Certified.threshold n s d hw he hu hd).1

theorem sparse (n s d : ℕ) (lo : 2 ≤ D) (hi : D ≤ residualDepth (positions s (d+2)))
    (hw : 1 ≤ (W:ℝ)) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (hd : 0 < (δ:ℝ)) :
    let m := positions s (d+2)
    let b := Threshold.blocks m d D
    let u := Sparse.accuracy m d D W ε
    let k := Sparse.limit D u
    Learns (Program.sparse m d D W ε δ) (n := n) (fun Y => Nonempty (MarginCircuit Y s (d+2) W))
      (marginBatch ε δ ((Reduction.machine n k u).queries b)) (charge b u k) ε δ :=
  learns (Program.valid_sparse ..) (Program.sparse_bound n _ d lo hw he hu hd)
    (Run.sparse_eq ..) (Sparse.trade n s d lo hi hw he hu hd).1

theorem main (n d : ℕ) (hs : 1 ≤ s) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1)
    (hd : 0 < (δ:ℝ)) :
    let c := Realizable.costs s d ε
    Learns (Program.realizable s d ε δ) (n := n)
      (fun Y => ∃ f, Computes s (d+3) f ∧ Y = Agnostic.sign f)
      (mainQ n s d ε δ) (min c.1 c.2) ε δ :=
  learns (Program.valid_realizable ..) (Program.realizable_bound n s d he hu hd)
    (by rw [Program.realizable_eq]; exact Run.realizable_eq ..) (Certified.main n d hs he hu hd).1

set_option exponentiation.threshold 512 in
theorem parity (n r : ℕ) (signed : Bool) (he : 0 < (ε:ℝ)) (hd : 0 < (δ:ℝ)) :
    let p := Program.short signed r ε δ
    let q := Parity.batchSize n r ε δ
    Access p q (2^64*(parityFactor r (8*(n+2)) ε δ)^30720) (id : Score (Word n) → _) ∧
      ∀ y, ((p.execute n).train y).Supports (Parity.output signed r) ∧
        ((p.execute n).train y).prob (fun h => ∃ s b, (Bucket.support s).card ≤ r ∧
          risk y.val (Parity.parity signed b s).val + ε < risk y.val h.val) ≤ δ := by
  let p := Program.short signed r ε δ
  let z := lg r + Params.bits (1/ε) + dim n + conf δ + 10
  obtain ⟨_,dev,h⟩ := parity_work n r signed he hd
  have ok := Run.proper_eq n r signed ε δ
  have budget := Program.proper_bound n r signed he hd
  have cap : 2^z ≤ parityFactor r (8*(n+2)) ε δ := parity_factor r (expand n) ε δ
  have factor (j : ℕ) : 2^(z*j) ≤ (parityFactor r (8*(n+2)) ε δ)^j :=
    (pow_mul 2 z j).le.trans (Nat.pow_le_pow_left cap j)
  refine ⟨access (p := p) trivial ?_ ok dev ?_,fun y => ?_⟩
  · have a : (p.execute n).coins ≤ 2^(6*(60*z)+12) :=
      budget.1.trans (bits_size (le_refl _) (Parity.budget n r he hd).dimension)
    have b : p.visits n ≤ 2^((60*z)*49) := budget.2.trans_eq (pow_mul _ _ _).symm
    refine le_trans ?_ (Nat.mul_le_mul_left (2^64) (factor 30720))
    rw [← pow_add]
    exact grow (plus (grow a (show _ ≤ 63+z*30720 by omega)) (grow b (by omega))) (by omega)
  · letI : Fact (4 ≤ Parity.base n r ε δ) := ⟨(Parity.budget n r he hd).base⟩
    refine Program.deliver (p := p) trivial budget
      (le_trans ?_ (Nat.mul_le_mul_left (2^64) (factor 30720)))
    rw [← pow_add]
    exact grow (power (le_refl (2^(60*z))) 512) (by omega)
  · have eq := ok.2.2 y
    dsimp only [id] at eq
    simp only [Program.execute,eq]
    exact h y

end DNF.Verified
