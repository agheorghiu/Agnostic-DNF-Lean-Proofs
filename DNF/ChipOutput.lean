import DNF.ChipPool
import DNF.Output

/-! Transfer the guarantees directly to the distribution of the lists of
Boolean instructions returned by the executable compiler. The gate and
probe bounds hold even for transcripts which the oracle never produces. -/
namespace DNF
open Restriction Circuit Run
variable {Y : Type} {n q t E : ℕ} {ε δ : ℝ} {p : Run.Program} {lab : Y → Score (Word n)}

namespace Schedule

/-- The work allowance uses only integer and rational operations. -/
def limit (n E : ℕ) (δ : ℚ) :=
  2^(122880*E+64) * ((8*(n+2))^16 * (2*(bits (1/δ)+2)))^512

def properLimit (n r : ℕ) (ε δ : ℚ) :=
  2^64 * (2*(r+2) * (2*(⌈1/ε⌉₊+1)) * (8*(n+2)) * (2*(bits (1/δ)+2)) * 1024)^30720

set_option exponentiation.threshold 512 in
theorem limit_eq (n E : ℕ) (δ : ℚ) : limit n E δ = Cost.allowance n E δ := by
  rw [limit,bits_eq]; push_cast; rfl

set_option exponentiation.threshold 30720 in
theorem properLimit_eq (n r : ℕ) (ε δ : ℚ) :
    properLimit n r ε δ = 2^64 * (Cost.parityFactor r (8*(n+2)) ε δ)^30720 := by
  rw [properLimit,bits_eq,← ceil_cast (1/ε)]
  push_cast
  rfl

end Schedule

def Run.Program.hardware (n : ℕ) (p : Program) (v : p.Valid) (t : ℕ)
    (z : Word (p.execute n).coins) (r : Word (p.execute n).queries) :=
  Hardware.train (p.candidates n v z r) t

noncomputable def Run.Program.binary (n : ℕ) (p : Program) (v : p.Valid) (t : ℕ)
    (y : Score (Word n)) : Law (Stored.Program (Fin n) (Hardware.gates t)) :=
  (uniform _).bind fun z => (Oracle.oracle y (((p.execute n).prepare z).1)).map
    (p.hardware n v t z)

namespace Verified

theorem Access.hardware (h : Access p q t lab) (z : Word (p.execute n).coins)
    (r : Word (p.execute n).queries) :
    let u := p.candidates n h.1 z r
    let d := Hardware.programs u (Hardware.gates t) (Hardware.width t)
    let c := p.hardware n h.1 t z r
    Hardware.best u d = u.index ∧ c.body.length ≤ t ∧ ∀ x : Word n,
      (c.eval x).1 = ((p.execute n).prepare z).2 r x ∧
      Hardware.visits u d Hardware.references x ≤ t ∧
      Hardware.visits u d Hardware.probes x ≤ t*(t+1) := by
  intro u d c
  have safe := Hardware.safe (h.emitted z r).1
  exact ⟨Hardware.best_ok safe,c.bound.trans (Hardware.budget safe),fun x =>
    ⟨(Hardware.train_ok safe x).trans ((h.emitted z r).2.2 x).1,
      Hardware.visits_ok safe x⟩⟩

theorem Access.binary (h : Access p q t lab) (y : Score (Word n)) :
    (p.binary n h.1 t y).map Stored.hypothesis = (p.execute n).train y := by
  apply Law.same
  intro f
  simp only [Run.Program.binary,Learner.train,Law.avg_bind,Law.avg_map,Function.comp_apply]
  refine Law.congr _ fun z => Law.congr _ fun r => congrArg f (Subtype.ext (funext fun x => ?_))
  exact congrArg signOf ((h.hardware z r).2.2 x).1

theorem Competitive.binary {C : Pred n → Prop} (h : Competitive p C q E ε δ)
    (y : Score (Word n)) :
    (p.binary n h.1.1 (Cost.allowance n E δ) y).prob (fun c => ∃ f, C f ∧
      risk y.val (Circuit.signed f) + ε < risk y.val (Stored.hypothesis c).val) ≤ δ := by
  have a := h.2 y
  rw [← h.1.binary y] at a
  exact a

theorem Learns.binary {C : Hyp (Word n) → Prop} (h : Learns p C q E ε δ)
    (Y : Hyp (Word n)) (hy : C Y) :
    (p.binary n h.1.1 (Cost.allowance n E δ) (Threshold.label Y)).prob
      (fun c => ε < risk Y.val (Stored.hypothesis c).val) ≤ δ := by
  have a := h.2 Y hy
  rw [← h.1.binary (Threshold.label Y)] at a
  exact a

theorem binary_parity (n r : ℕ) (signed : Bool) {ε δ : ℚ}
    (he : 0 < (ε:ℝ)) (hd : 0 < (δ:ℝ)) (y : Score (Word n)) :
    let p := Program.short signed r ε δ
    let μ := p.binary n (by trivial) (Schedule.properLimit n r ε δ) y
    (μ.map Stored.hypothesis).Supports (Parity.output signed r) ∧
      μ.prob (fun c => ∃ s b, (Bucket.support s).card ≤ r ∧
        risk y.val (Parity.parity signed b s).val + ε < risk y.val (Stored.hypothesis c).val) ≤ δ := by
  rw [Schedule.properLimit_eq]
  obtain ⟨h,a⟩ := parity n r signed he hd
  have b := a y
  rw [← h.binary y] at b
  exact b

end Verified
end DNF
