import DNF.UniformDyadic
import DNF.UniformResults

/-! Real error and confidence requests. The machine input is finite:
the two requested precisions and an upper weight bound are supplied
as powers of two. No program has access to a real-number oracle. -/
noncomputable section
namespace DNF.Uniform
open Restriction Circuit Cost Params
variable {n s d : ℕ} {f : Family} {sign : Bool} {W W' ε ε' δ δ' : ℝ} {μ : Distribution n}

theorem Success.weaken (h : Success f s d sign W' ε' δ' μ)
    (a : W ≤ W') (b : ε' ≤ ε) (c : δ' ≤ δ) : Success f s d sign W ε δ μ := by
  have ag {C : Pred n → Prop} (p : Results.Competitive C ε' δ' μ) :
      Results.Competitive C ε δ μ := by
    intro y
    refine le_trans ?_ ((p y).trans c)
    apply Law.prob_mono
    rintro g ⟨v,hv,e⟩
    exact ⟨v,hv,lt_of_le_of_lt (add_le_add_left b _) e⟩
  have err {Y : Hyp (Word n)}
      (p : (μ (Threshold.label Y)).prob (fun g => ε' < risk Y.val g.val) ≤ δ') :
      (μ (Threshold.label Y)).prob (fun g => ε < risk Y.val g.val) ≤ δ :=
    (Law.prob_mono _ fun _ e => lt_of_le_of_lt b e).trans (p.trans c)
  have more {Y : Hyp (Word n)} (p : Nonempty (MarginCircuit Y s (d+2) W)) :
      Nonempty (MarginCircuit Y s (d+2) W') := by
    obtain ⟨t⟩ := p
    exact ⟨{t with bound := t.bound.trans a}⟩
  cases f <;> simp only [Success] at h ⊢
  · exact ag h
  · exact ag h
  · exact ag h
  · exact fun Y g => err (h Y g)
  · exact fun Y g => err (h Y (more g))
  · exact fun Y g => err (h Y (more g))
  · exact fun Y g => err (h Y (more g))
  intro y
  refine ⟨(h y).1,le_trans ?_ ((h y).2.trans c)⟩
  apply Law.prob_mono
  rintro g ⟨t,i,hs,e⟩
  exact ⟨t,i,hs,lt_of_le_of_lt (add_le_add_left b _) e⟩

/-- `s` is the size, width or parity degree bound, according to the family.
`d` counts layers above two (above three for the realizable learner). -/
structure Request where
  n : ℕ
  s : ℕ
  ε : ℝ
  δ : ℝ
  d : ℕ := 0
  D : ℕ := 0
  W : ℝ := 1
  signed : Bool := false

namespace Request
def m (p : Request) := positions p.s (p.d+2)
def encode (p : Request) : Public :=
  ⟨p.n,p.s,lower p.ε,lower p.δ,p.d,p.D,upper p.W,p.signed⟩

structure Valid (f : Family) (p : Request) : Prop where
  size : 1 ≤ p.s
  pos : 0 < p.ε
  unit : p.ε ≤ 1
  conf : 0 < p.δ
  prob : p.δ ≤ 1
  weight : 1 ≤ p.W
  args : match f with
    | .dnf | .width => p.d = 0 ∧ p.D = 0 ∧ p.W = 1
    | .ac | .main => p.D = 0 ∧ p.W = 1
    | .trade | .sparse => 2 ≤ p.D ∧ p.D ≤ Switch.residualDepth p.m
    | .threshold => p.D = 0
    | .parity => p.s ≤ p.n ∧ p.d = 0 ∧ p.D = 0 ∧ p.W = 1

variable {p : Request}
theorem compact (p : Request) : p.encode.Compact := ⟨low_length _,low_length _,high_length _⟩

theorem Valid.public (h : Valid f p) : Public.Valid f p.encode := by
  have e := lowering h.pos h.unit
  refine ⟨e.1,(lowering h.conf h.prob).1,h.weight.trans (rounding h.weight).1,
    fun _ => e.2.1.trans h.unit,?_⟩
  have w : p.W = 1 → upper p.W = 1 := fun a => a.symm ▸ upper_one
  cases f with
  | dnf | width => exact ⟨h.size,h.args.1,h.args.2.1,w h.args.2.2⟩
  | ac | main => exact ⟨h.size,h.args.1,w h.args.2⟩
  | trade | sparse | threshold => exact h.args
  | parity => exact ⟨h.args.2.1,h.args.2.2.1,w h.args.2.2.2⟩

theorem Valid.success (h : Valid f p) {M : Machine} {t : ℕ}
    (g : Public.Guarantee M f p.encode t) :
    Success f p.s p.d p.signed p.W p.ε p.δ (p.encode.distribution f M) :=
  g.ok.weaken (rounding h.weight).1 (lowering h.pos h.unit).2.1 (lowering h.conf h.prob).2.1

theorem Valid.logs (h : Valid f p) :
    Agnostic.U p.s p.ε ≤ Agnostic.U p.s p.encode.ε ∧
    Agnostic.U p.s p.encode.ε ≤ Agnostic.U p.s p.ε + 1 := by
  have e := lowering h.pos h.unit
  exact ⟨bits_le.mpr ((div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*p.s)
    e.1 e.2.1).trans (bits_le.mp le_rfl)),roundedU p.s h.pos h.unit⟩

theorem Valid.accuracy (h : Valid f p) :
    Threshold.amt p.m p.d p.D p.encode.W p.encode.ε ≤ Threshold.amt p.m p.d p.D p.W p.ε + 2 := by
  let b := Threshold.blocks p.m p.d p.D
  let c : ℝ := 256*b*2*Circuit.factor p.m^(p.d+1)
  have pc : 0 ≤ c := by unfold c Circuit.factor; positivity
  have a := roundedMargin h.pos h.unit h.weight pc
  have r (w : ℝ) : c*w = 256*b*Threshold.M p.m p.d w := by unfold c Threshold.M; ring
  rw [r,r] at a
  change max (64*p.D) (bits (256*b*Threshold.M p.m p.d (upper p.W)/(lower p.ε:ℝ))) ≤
    max (64*p.D) (bits (256*b*Threshold.M p.m p.d p.W/p.ε)) + 2
  omega

end Request
end DNF.Uniform
