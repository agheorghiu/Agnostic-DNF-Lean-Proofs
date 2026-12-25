import DNF.UniformInput

/-! The query bound is separate from the machine cost. In particular,
there is no description-enumeration term in the tradeoff query count. -/
noncomputable section
namespace DNF.Uniform.Public
open Cost

def calls (x : Public) : Family → ℕ
  | .dnf => agnQ x.n 0 (x.u+2) x.ε x.δ
  | .width => agnQ x.n 0 x.width x.ε x.δ
  | .ac => agnQ x.n x.d x.wide x.ε x.δ
  | .main => mainQ x.n x.s x.d x.ε x.δ
  | .trade => tradeQ x.n x.m x.d x.D x.W x.ε x.δ
  | .threshold => fastQ x.n (Threshold.beta x.m (x.d+1)) x.d x.W x.ε x.δ
  | .sparse =>
    let u := Sparse.accuracy x.m x.d x.D x.W x.ε
    marginBatch x.ε x.δ ((Reduction.machine x.n (Sparse.limit x.D u) u).queries
      (Threshold.blocks x.m x.d x.D))
  | .parity => Parity.batchSize x.n x.s x.ε x.δ

def queryLimit (x : Public) : Family → ℕ
  | .trade => Arithmetic.bound x.n
      (Threshold.blocks x.m x.d x.D * Threshold.amt x.m x.d x.D x.W x.ε) x.δ
  | .sparse => Arithmetic.bound x.n
      (Threshold.blocks x.m x.d x.D * Sparse.accuracy x.m x.d x.D x.W x.ε) x.δ
  | .parity => (parityFactor x.s (2*(dim x.n+1)) x.ε x.δ)^50
  | f => Arithmetic.bound x.n (x.exponent f) x.δ

variable {x : Public} {f : Family}
theorem Valid.queries (h : Valid f x) : x.calls f ≤ x.queryLimit f := by
  cases f with
  | dnf => exact (Cost.agnostic x.n 0 (show 2 ≤ x.u+2 from Nat.le_add_left ..) h.pos h.conf).1
  | width => exact (Cost.agnostic x.n 0 (show 2 ≤ x.width from Nat.le_add_left ..) h.pos h.conf).1
  | ac =>
    have a : 2 ≤ x.wide := (by omega : 2 ≤ 3+x.u).trans (Agnostic.wide_room ..)
    exact (Cost.agnostic x.n _ a h.pos h.conf).1
  | main => exact main_queries _ _ h.pos (h.unit (by decide)) h.conf _
  | trade =>
    exact (Certified.trade x.n x.s x.d h.args.1 h.args.2 h.weight h.pos
      (h.unit (by decide)) h.conf).2
  | threshold =>
    exact (Certified.threshold x.n x.s x.d h.weight h.pos (h.unit (by decide)) h.conf).2.1
  | sparse =>
    exact (Sparse.trade x.n x.s x.d h.args.1 h.args.2 h.weight h.pos
      (h.unit (by decide)) h.conf).2
  | parity => exact (parity_size _ _ h.pos h.conf).1

end DNF.Uniform.Public
