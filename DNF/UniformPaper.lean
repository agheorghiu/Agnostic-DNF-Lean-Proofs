import DNF.UniformExponents

/-! The uniform learning theorem with the exponents, two query
tradeoffs, and parity polynomial expressed at the original request. -/
noncomputable section
namespace DNF.Uniform
open Cost Params
namespace Request
variable {p : Request} {f : Family}

/-- The degree `k` is independent of all public inputs. -/
def time (p : Request) (f : Family) (E k : ℕ) :=
  let t := if f = .parity then 2^64 * (2 * parityFactor p.n (8*(p.n+2)) p.ε p.δ)^30720
    else allowance p.n E p.δ
  (t+2)^k

def queries (p : Request) (f : Family) (E : ℕ) :=
  match f with
  | .trade => Arithmetic.bound p.n (p.directions*p.level) p.δ
  | .sparse => Arithmetic.bound p.n (p.directions*p.sparseLevel) p.δ
  | .parity => (2 * parityFactor p.s (2*(dim p.n+1)) p.ε p.δ)^50
  | _ => Arithmetic.bound p.n E p.δ

private theorem factor_le (h : Valid f p) {r : ℕ} (g : p.s ≤ r) (n : ℕ) :
    parityFactor p.s n (lower p.ε) (lower p.δ) ≤ 2 * parityFactor r n p.ε p.δ := by
  have c : ⌈1/(lower p.ε:ℝ)⌉₊ ≤ 2*⌈1/p.ε⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (lowering h.pos h.unit).2.2.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  rw [parityFactor,parityFactor,lower_bits]
  have a : 2*(p.s+2) ≤ 2*(r+2) := by omega
  have b : 2*(⌈1/(lower p.ε:ℝ)⌉₊+1) ≤ 2*(2*(⌈1/p.ε⌉₊+1)) := by omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)))).trans_eq ?_
  ring

set_option exponentiation.threshold 30720 in
theorem Valid.time (h : Valid f p) (k : ℕ) :
    (p.encode.budget f + 2)^k ≤ p.time f (p.encode.exponent f) k := by
  unfold Request.time
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  rw [Public.budget]
  by_cases z : f = .parity
  · subst f
    rw [if_pos rfl,if_pos rfl,Schedule.properLimit_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factor_le h h.args.1 _) _)
  rw [if_neg z,if_neg z]
  change allowance p.n _ (lower p.δ) ≤ allowance p.n _ p.δ
  rw [allowance,allowance,lower_bits]

private theorem bound_le {a b : ℕ} (n : ℕ) (δ : ℝ) (e : a ≤ b) :
    Arithmetic.bound n a (lower δ) ≤ Arithmetic.bound n b δ := by
  unfold Arithmetic.bound Cost.conf
  rw [lower_bits]
  exact pow2 (by omega)

theorem Valid.calls (h : Valid f p) : p.encode.queryLimit f ≤ p.queries f (p.encode.exponent f) := by
  cases f with
  | trade => exact bound_le p.n p.δ (Nat.mul_le_mul_left p.directions h.accuracy)
  | sparse => exact bound_le p.n p.δ (Nat.mul_le_mul_left p.directions h.sparseAccuracy)
  | parity => exact Nat.pow_le_pow_left (factor_le h le_rfl _) _
  | _ => exact bound_le p.n p.δ le_rfl

/-- The statistical and resource statements use the very same public
encoding. In `execution`, machine time includes one worst-case prediction.
`program.circuit` bounds the size of the deterministic output. -/
structure Theorem (M : Machine) (k : ℕ) (f : Family) (p : Request) : Prop where
  growth : p.Growth f (p.encode.exponent f)
  execution : Public.Guarantee M f p.encode (p.time f (p.encode.exponent f) k)
  queryBound : (p.encode.learner f).queries ≤ p.queries f (p.encode.exponent f)
  success : Success f p.s p.d p.signed p.W p.ε p.δ (p.encode.distribution f M)

end Request

/-- Uniform learning for the size and width DNF/CNF classes, agnostic
and realizable circuits, both threshold algorithms, sparse reconstruction
and proper parity learning. Only the family is fixed before the machine. -/
theorem paper (f : Family) : ∃ M : Machine, ∃ k : ℕ, ∀ p : Request, Request.Valid f p →
    Request.Theorem M k f p := by
  obtain ⟨M,k,e⟩ := Public.endToEnd f
  refine ⟨M,k,fun p h => ?_⟩
  have a := e p.encode h.public p.compact
  exact ⟨h.growth,a.more (h.time k),a.queries.trans h.calls,h.success a⟩
end DNF.Uniform
