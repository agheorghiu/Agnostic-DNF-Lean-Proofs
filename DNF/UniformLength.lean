import DNF.UniformInput
import DNF.UniformScale

/-! Input lengths. Long rational representations are charged explicitly.
For ordinary parameter encodings (including powers of two), the original
work allowance already covers the entire input. -/
noncomputable section
namespace DNF.Uniform.Public
open Cost Params
variable {x : Public} {f : Family}

structure Compact (x : Public) : Prop where
  err : height x.ε ≤ bits (1/(x.ε:ℝ))+1
  tail : height x.δ ≤ bits (1/(x.δ:ℝ))+1
  weight : height x.W ≤ bits (x.W:ℝ)+1

def digits (x : Public) := max (max (height x.ε) (height x.δ)) (height x.W)

theorem Valid.covers (h : Valid f x) (a : f ≠ .parity) :
    Covers x.s x.d x.D x.W x.ε (x.exponent f) := by
  have hu := h.unit a
  cases f with
  | dnf =>
    obtain ⟨hs,hd,hD,hw⟩ := h.args
    rw [exponent,u,Schedule.U_eq,hd,hD,hw,Rat.cast_one]
    exact Covers.dnf hs h.pos hu
  | width =>
    obtain ⟨_,hd,hD,hw⟩ := h.args
    rw [exponent,width,Schedule.bits_eq,Rat.cast_div,Rat.cast_one,hd,hD,hw,Rat.cast_one]
    have := lg_le x.s
    exact Covers.agnostic (by omega) (by omega) (by omega) (by omega)
  | ac =>
    obtain ⟨hs,hD,hw⟩ := h.args
    rw [exponent,wide,u,Schedule.U_eq,hD,hw,Rat.cast_one]
    exact Covers.ac _ hs h.pos hu
  | main =>
    obtain ⟨_,hD,hw⟩ := h.args
    rw [exponent,hD,hw,Rat.cast_one]
    exact Covers.main _ _ h.pos hu
  | trade =>
    exact Covers.localBound (m := x.m) rfl h.weight h.pos hu (charge_ge ..)
  | threshold =>
    have g : x.D = 0 := h.args
    rw [g]; exact Covers.fast rfl h.weight h.pos hu
  | sparse =>
    exact Covers.localBound (m := x.m) rfl h.weight h.pos hu
      ((le_max_right _ _).trans (charge_ge ..))
  | parity => exact (a rfl).elim

theorem Valid.sizes (h : Valid f x) :
    max (max x.n (lg x.s)) (max x.d (lg x.D)) ≤ x.budget f ∧
    max (max (bits (1/(x.ε:ℝ))+1) (bits (1/(x.δ:ℝ))+1)) (bits (x.W:ℝ)+1) ≤ x.budget f := by
  have dc : bits (1/(x.δ:ℝ))+1 ≤ 2^Cost.conf x.δ := top _
  by_cases a : f = .parity
  · subst f
    obtain ⟨hd,hD,hw⟩ := h.args
    let R := Parity.base x.n x.s x.ε x.δ
    have r : R ≤ x.budget .parity := by
      rw [budget,if_pos rfl]; exact parityLimit ..
    have g : lg x.s + bits (1/(x.ε:ℝ)) + 1 ≤ R :=
      grow Nat.lt_two_pow_self.le (by omega)
    have v : bits (1/(x.δ:ℝ))+1 ≤ R := grow dc (by omega)
    have u := (Parity.budget x.n x.s h.pos h.conf).dimension
    rw [hd,hD,hw,Rat.cast_one,bits_one]
    have := lg_le 0
    exact ⟨(max_le (max_le u (by omega)) (max_le (Nat.zero_le _) (by omega))).trans r,
      (max_le (max_le (by omega) v) (by omega)).trans r⟩
  have g := h.covers a
  have r : Arithmetic.bound x.n (x.exponent f) x.δ ≤ x.budget f := by
    rw [budget,if_neg a]; exact Uniform.limit ..
  have z := (Cost.pow2 (show 240*x.exponent f ≤
    240*x.exponent f + 16*dim x.n + Cost.conf x.δ by omega)).trans r
  exact ⟨max_le (max_le ((Arithmetic.room ..).1.trans r) (g.size.trans z))
      (max_le (g.depth.trans z) (g.cutoff.trans z)),
    max_le (max_le (g.error.trans z) ((grow dc (by omega)).trans r)) (g.weight.trans z)⟩

theorem Valid.scale (h : Valid f x) :
    max x.size (x.budget f) = max x.digits (x.budget f) := by
  rw [size,max_assoc,max_left_comm,max_eq_right h.sizes.1]
  rfl

theorem Compact.fits (c : Compact x) (h : Valid f x) : x.digits ≤ x.budget f :=
  (max_le_max (max_le_max c.err c.tail) c.weight).trans h.sizes.2

theorem Compact.scale (c : Compact x) (h : Valid f x) : max x.size (x.budget f) = x.budget f :=
  (h.scale).trans (max_eq_right (c.fits h))

end DNF.Uniform.Public
