# Lean proofs for the DNF and AC⁰ learning paper

**Reading the paper alongside the proofs?** The [proof guide](PROOF_GUIDE.md)
walks through Theorem 1.1, maps all 23 numbered statements to specific Lean
lines, and explains how to check the hypotheses, conclusions and costs.

[DNF.lean](DNF.lean) imports the library. [Audit.lean](Audit.lean) indexes all 23
numbered results, including both appendices. The table below links to the
statements and proofs. Several paper results combine a mathematical bound,
an algorithm and cost estimates; these have separate Lean declarations.

For the learning results, start with [Uniform.paper](DNF/UniformPaper.lean).
It proves a uniform time bound, query bounds and the statistical guarantee
for the same learner. The machine and the polynomial degree are fixed before
the dimension, depth, size bound, tolerances, coins and labels are chosen.

## Verification

Use [elan](https://github.com/leanprover/elan) and run these commands in `lean/`:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Smoke.lean
```

The cache step downloads precompiled Mathlib dependencies. The toolchain is
Lean **4.19.0**; `lake-manifest.json` pins Mathlib **v4.19.0** at
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Keep the manifest when copying
the project. `.lake/` is generated locally.

The audit prints dependencies for the indexed declarations, then starts
from **every theorem** in every imported `DNF` module, including private
theorems, and follows dependencies through definitions. It fails on an
axiom outside `propext`, `Classical.choice` and `Quot.sound`. This catches
`sorryAx` too. [Smoke.lean](Smoke.lean) exercises small executable examples,
including repeated addresses, an intentional overflow in an intermediate
product, a compiled fractional comparison and a tie on held-out examples.
It also checks loop and scan costs, binary query coordinates and execution
of a serialized Boolean predictor.
The examples use small arrays; the worst-case learning schedules have very
large constants.

To inspect a statement with all its hypotheses, open its linked file or run
`lake env lean` on a file such as:

```lean
import DNF
#check DNF.Uniform.paper .main
#print DNF.Uniform.Request.Theorem
#print DNF.Uniform.Public.Guarantee
#print DNF.Uniform.Machine.Implements
#check DNF.Certified.main
#print DNF.Verified.Access
#check DNF.Verified.Competitive.output
#check DNF.Verified.Access.combined
#check DNF.Verified.Competitive.binary
#check DNF.Verified.Learns.binary
#check DNF.Obstruction.large_grid
#check DNF.Tribes.hard_dnf
#check DNF.DETT.hard_dnf
```

## Paper index

All names in the table have prefix `DNF.`. The labels are the ones in the
LaTeX source, so the index also works after section renumbering.

| Paper label | Lean entry points | Scope |
| --- | --- | --- |
| `thm:dnf` | [Certified.dnf, Certified.width](DNF/Certified.lean), [Verified.dnf, Verified.width](DNF/Verified.lean) | Agnostic DNF/CNF union, by size or width |
| `thm:main` | [Certified.main](DNF/Certified.lean), [Cost.minimum](DNF/Minimum.lean), [Verified.main](DNF/Verified.lean) | Realizable circuits and the minimum of the two exponents |
| `thm:agnostic-ac` | [Certified.agnostic_ac](DNF/Certified.lean), [Verified.agnostic_ac](DNF/Verified.lean) | Agnostic circuits |
| `prop:grid` | [Cartesian.grid, convex_grid, nonadaptive, uniform_address, calculation_count](DNF/Cartesian.lean) | Correlation, convex potential, queries and evaluation |
| `prop:criterion` | [Quadratic.criterion](DNF/Potential.lean), [Quadratic.derivative](DNF/Convex.lean), [agnostic_validation](DNF/Validation.lean) | Repeated reconstructions, rounding and validation |
| `cor:margin` | [margin](DNF/Validation.lean) | From expected correlation error to high-probability classification |
| `lem:reverse` | [Reverse.reverse_expansion](DNF/ReverseCount.lean) | Exact signed list, multiplicity by number of extra fixings, expected length |
| `lem:firsthit` | [Pattern.first_hit](DNF/FirstHit.lean) | Fractional moments of first-hit probabilities |
| `lem:describe` | [Naming.describe_first, Naming.FirstUse.encoded](DNF/Appearance.lean) | Disjoint underapproximation and first-appearance encoding |
| `lem:bucket` | [Access.bucket, Access.records](DNF/BucketAccess.lean), [Bucket.find_short](DNF/Search.lean) | Simultaneous heavy-parity recovery and access costs |
| `cor:agnostic-parities` | [Cost.parity_work](DNF/Work.lean), [Verified.parity](DNF/Verified.lean) | Proper signed and unsigned short parity learners |
| `lem:local` | [Access.local_tests](DNF/Standalone.lean), [Naming.match_first](DNF/Appearance.lean), [Line.Calibrated.interval](DNF/Regions.lean) | Short descriptions, literal-counted CNFs and monotone calibration |
| `lem:reduce` | [Access.reconstruction](DNF/Standalone.lean), [Reduction.rho](DNF/Reduction.lean), [Params.setup](DNF/Parameters.lean) | Two restrictions, auxiliary randomness, common error and costs |
| `lem:switch` | [Switch.mixed](DNF/Regions.lean), [Switch.common_tree](DNF/Switching.lean) | Mixed DNF/CNF families and the common-depth tail |
| `lem:one` | [Circuit.one, Circuit.surviving](DNF/One.lean) | Layer reduction with a failure event |
| `lem:many` | [many_circuit](DNF/Learning.lean), [Circuit.signed_terms](DNF/Polarity.lean) | Exact representation, including lists of unit-sign terms |
| `thm:trade` | [Certified.trade](DNF/Certified.lean), [Verified.trade](DNF/Verified.lean) | Margin circuits; separate query and time exponents |
| `lem:match` | [Access.match_parities](DNF/Standalone.lean) | Parity-only line algorithm |
| `lem:weighted` | [weighted_circuit](DNF/Learning.lean), [Spectrum.norm](DNF/Norm.lean) | Expected weighted Fourier mass on a random line |
| `thm:threshold` | [Certified.threshold](DNF/Certified.lean), [Cost.threshold_scale](DNF/ThresholdScale.lean), [Verified.threshold](DNF/Verified.lean) | Learning thresholds via short parities |
| `lem:sparse` | [Sparse.sparse](DNF/Sparse.lean), [Sparse.trade, Sparse.parameters](DNF/SparseLearner.lean) | Disjoint explicit clauses, full literal count and alternate learner |
| `prop:grid-size` | [Obstruction.large_grid](DNF/GridWitness.lean), [Obstruction.grid_size](DNF/GridSize.lean) | Appendix A: distinct grid points for a monotone read-once witness |
| `prop:global-fourier` | [Tribes.hard_dnf, Tribes.learned_support](DNF/Coordinates.lean), [Tribes.witnesses, Tribes.Witness.regression](DNF/AppendixB.lean) | Appendix B: global approximation, regression, concentration and hidden shifts |

For the sampled Cartesian grid in §1.3 and its connection to the earlier
work cited in §1.4, see the [guide to Proposition 4.1](PROOF_GUIDE.md#proposition-41-grid-reconstruction).
`Cartesian.eval` uses predictions from one block as labels for the next.
`Cartesian.correlation` adds the losses against one fixed comparator.

The Appendix A bound is conditional on the grid budget and the stated
dictionary assumptions. Its failure bound is
`2 n^(-α) + 2 (log₂ n)²/n`, proved to tend to zero.

**Appendix B has two constructions.** For `n^(-a) ≤ ε ≤ 1/8` and
sufficiently large `n`, write `S = Tribes.scale n ε = n^(log₂(1/ε)/64)`.

* **Proposition B.1.** [Tribes.hard_dnf](DNF/Coordinates.lean#L119) gives a
  monotone read-once DNF. [Tribes.witnesses](DNF/AppendixB.lean#L30) supplies
  deterministic labels for the same construction. Approximating the sign
  to mean absolute error `2ε` or matching its absolute loss against those
  labels within `2ε` requires spectral norm at least `2S` and at least
  `S` nonzero coefficients. This witness also gives the sparse threshold
  representation and the obstruction to learning from large coefficients
  (`Witness.empty_report`, `Witness.blind_limit`).
* **Final paragraph, p. 43.** [DETT.hard_dnf](DNF/DETT.lean#L227) derives
  the spectral norm bound `S` for general DNFs from the modulo-three
  construction in De et al., Theorem 5.9. Lean proves the
  [small-bias estimate](DNF/ModThree.lean#L143) and uses the
  [bounded density](DNF/ModThree.lean#L124) to transfer the bound to
  uniform approximation. See the [proof walkthrough](PROOF_GUIDE.md#the-general-dnf-bound-from-small-bias).

## Reading the statements

* `Restriction.Word n` is `Fin n → Bool`. A restricted function stays on
  this cube and ignores fixed coordinates. `Narrow (w+1)` means width at
  most `w`. A `Pattern` gives a forbidden assignment for a CNF clause.
  `Agnostic.Size` allows either polarity and thus includes both classes.
* [Law](DNF/Law.lean) represents random choices by expectations. `bind`
  composes conditional choices. `Oracle.oracle` makes fresh independent
  draws at all positions, including repeats. [Run.table](DNF/RunBatch.lean)
  retains the column at the first occurrence of each point within a trial.
  `Results.Competitive` bounds the probability that **any** comparator beats
  the returned sign by more than the allowed excess error.
* [Circuit.Computes](DNF/Circuits.lean) uses ranked AND/OR gates and literal
  inputs. `d` counts layers above two in the agnostic and threshold-child
  statements, and above three in the realizable main theorem. Thus the
  depth-three specialization is `Certified.main n 0`. Internal negations
  are handled by `Circuit.SignedDAG.push`.
* [Cost](DNF/Counts.lean) uses `lg x = ⌈log₂(x+1)⌉`. Integer inequalities
  clear logarithmic denominators and bound eighth roots via eighth powers.
  [Regimes](DNF/Regimes.lean) contains `polynomial_size`, `inverse_polylog`
  and `inverse_polynomial`. [Budgets](DNF/Budgets.lean) gives the explicit
  `allowance n E δ`, polynomial in `n` and the confidence bit count times
  `2^(122880 E + 64)`.

## Uniform running time

[Uniform.paper](DNF/UniformPaper.lean) has the following quantifier order:

```lean
import DNF
open DNF.Uniform
example (f : Family) : ∃ M : Machine, ∃ k : ℕ, ∀ p : Request, Request.Valid f p →
    Request.Theorem M k f p := paper f
```

The family is `.dnf` or `.width` for `thm:dnf`, `.ac` for `thm:agnostic-ac`,
`.main` for `thm:main`, `.trade` for `thm:trade`, `.threshold` for
`thm:threshold`, `.sparse` for the alternative reconstruction after
`lem:sparse`, and `.parity` for `cor:agnostic-parities`. The sign bit is a
public input for `.parity`. `Request.Valid` gives the parameter ranges and
the defaults for unused fields.

### Inputs and guarantees

* [Uniform.Request.encode](DNF/UniformRequest.lean) specifies the finite
  input for real requests. Supply `ε` and `δ` rounded down to reciprocal
  powers of two and `W` rounded up to a power of two. The rounding rule is
  a mathematical specification of the input. The machine reads binary
  integers, including numerator/denominator pairs. The success event uses
  the **original** tolerances and weight bound. [Rounding bounds](DNF/UniformDyadic.lean)
  preserve the confidence bit count and increase `U` by at most one.
* For rational inputs, [Uniform.Public.allInputs](DNF/UniformResults.lean)
  bounds time by `(max digits budget + 2)^k`, where `digits` is the largest
  bit length of a rational numerator or denominator. `Public.endToEnd`
  gives `(budget + 2)^k` under [Public.Compact](DNF/UniformLength.lean).
  The encoding of every valid real request meets this condition.
* [Request.Growth](DNF/UniformExponents.lean) bounds the exponent `E` in
  terms of the original request, including both bounds on the realizable
  minimum. Except for parity, `Request.time` is `(allowance n E δ + 2)^k`.
  Since `k` is fixed, this is `poly(n,log(1/δ)) · 2^O(E)`. The realizable
  machine [compares the two exponents](DNF/UniformPublic.lean) before
  [constructing the chosen plan](DNF/UniformLearners.lean).
* [Public.calls](DNF/UniformBounds.lean) gives the exact number of queries.
  `Request.queries` keeps the `b·u` exponent for the trade and sparse
  learners, allowing two extra bits in `u` for rounding. The term for
  enumerating descriptions appears only in the time bound. For parity,
  time is polynomial in `n,1/ε,log(1/δ)` and the query count is polynomial
  in `r,1/ε,log(2+n),log(1/δ)` for `1 ≤ r ≤ n`.

### What the machine does

[Machine](DNF/UniformMachine.lean) consists of four finite programs:

1. `lengths` computes the number of fair bits and oracle replies from the
   [public input](DNF/UniformInput.lean). It receives no precomputed plan,
   time bound or circuit.
2. `prepare` uses the seed and public data to write **all** query addresses
   before receiving labels. [Mixed-radix indexing](DNF/UniformIndex.lean)
   decodes the seed. [Batch.address](DNF/UniformBatch.lean) includes the
   held-out sample. Every position is marginally uniform.
3. `train` receives the replies, seed and public data. The proof covers
   [template generation](DNF/UniformLibrary.lean), [residual updates](DNF/UniformLoop.lean),
   [Cartesian layers](DNF/UniformGrid.lean), [grid sequences](DNF/UniformChain.lean)
   and [proper parity recovery](DNF/UniformProper.lean).
   [PoolData.winner](DNF/UniformJudge.lean) counts validation errors and
   breaks ties by index. The program returns the winning Boolean circuit
   as an instruction tree.
4. `predict` takes just this tree, the dimension and a fresh word. Its
   output agrees with the specified learner on **every** seed, reply vector
   and test word. `Machine.Implements.law` proves equality of the induced
   hypothesis laws, including for stochastic labels at repeated addresses.

[Prog.run](DNF/Uniform.lean) defines the cost model. It uses immutable
pointer pairs and little-endian bit stacks. Pair operations and single-bit
reads, pushes and pops have constant cost. Stack length and loop counters
carry quadratic charges. A scan visits every occurrence of each subtree,
including shared ones. [Binary arithmetic](DNF/UniformArithmetic.lean) and
[rational schedule calculations](DNF/UniformRatio.lean) use derived programs.
`Fast` requires a single program and a single polynomial bound over the
entire input domain. Only its encoded input is passed to the program.

[Machine.total](DNF/UniformIO.lean) adds to the four runs the fair bits,
query and reply traffic, the prediction input, and the bit lengths of all
four programs' inputs and outputs. It charges the fully expanded predictor
on both write and read. `Public.Guarantee.total` bounds this sum in the
worst case. `Machine.Implements.gates` also bounds the corresponding list of
ordinary three-input Boolean gates. These are existence and cost proofs in
the stated machine model. The proof does not extract the existential
machine as a Lean executable or measure wall-clock time.

## Executable learners and other cost bounds

`Certified` handles real public parameters. `Verified` also supplies executable
learners for rational parameters. In [Run.Program](DNF/Traversal.lean),
`p.execute n` is a learner `d`. For a seed `z`, `(d.prepare z).1` gives the
whole query batch before any labels are seen. Given replies `r`, `p.emit n v z r`
uses the proof `v : p.Valid` and returns a finite rational circuit. Its
`predict` method takes only a fresh input and returns the Boolean result and
the evaluation counter. [Output](DNF/Output.lean) proves the risk guarantees
directly for this law on emitted programs.

The second output format is a list of Boolean instructions. Given the same
seed and replies, `p.hardware n v t z r` builds all the candidates as
`Stored.Program` values, counts mistakes on the validation set, and returns
the winning program. `(c.eval x).1` runs a returned program `c` on the bits
of `x`. Use `t = Schedule.limit n E δ` with the exponent `E` in the learning
theorem, or `Schedule.properLimit n r ε δ` for proper parities.
[Schedule](DNF/Public.lean) computes the dimensions and exponents from
rational parameters. The proof of `Verified.Access.hardware` ensures that
the size check in `Hardware.save` succeeds on every transcript under the
stated bounds. [ChipOutput](DNF/ChipOutput.lean) proves the law equality
and the risk bounds `Verified.Competitive.binary`, `Verified.Learns.binary`
and `Verified.binary_parity` for this output format.

The construction uses explicit rounding choices. It uses ceiling base-two
logarithms for sample bounds, `1024(d+1)²(U+1)` for the agnostic circuit
width, and a padded grid with independent sections. One extra bit of line
accuracy (`3u+1`) covers the padding error. The parity-only grid uses the
full precision as its degree cutoff. The realizable learner compares both
costs using public parameters. These variants are included in the proofs.

The following bounds use different units:

1. **Fixed public parameters.** [Cost.RunsWithin](DNF/Work.lean) quantifies
   over one Boolean device chosen before the oracle, coins, replies and
   prediction point. It charges coins, replies, all address circuits, two
   substitutions and a prediction. [Stored](DNF/Stored.lean) also counts
   sequential lookup probes. `Verified.Access.stored` proves equality of
   the resulting hypothesis laws. The stand-alone value-access lemmas
   use [Access.Implemented](DNF/Access.lean) with rational input precision.
2. **Executable schedules.** `Verified.Access.measured` bounds fair bits
   and weighted array traversals for preparation, training and a prediction.
   [Traversal](DNF/Traversal.lean) specifies the weights for address
   calculations, candidate evaluation and template generation. This
   implementation and the fixed device can encode the randomness differently.
3. **Generated rational code.** `Verified.Access.predictor` certifies each transcript,
   including unsuccessful searches. [Emit](DNF/Emit.lean) charges syntax,
   literals and addresses. [EmitChecked](DNF/EmitChecked.lean) bounds the
   numerator and denominator of intermediate fractions. [EmitCircuit](DNF/EmitCircuit.lean)
   proves Boolean simulation for each candidate, and [EmitLimits](DNF/EmitLimits.lean)
   bounds the aggregate candidate evaluation budget for validation and prediction.
4. **Executable Boolean compiler.** [Chip](DNF/Chip.lean) uses wires and
   three-input truth tables. [ChipDivide](DNF/ChipDivide.lean) and
   [ChipFraction](DNF/ChipFraction.lean) implement arithmetic, including
   binary long division and Euclidean reduction. [ChipCompile](DNF/ChipCompile.lean)
   compiles the rational code; [ChipAssembly](DNF/ChipAssembly.lean) resolves
   wires to finite backward references. [ChipJudge](DNF/ChipJudge.lean)
   verifies binary mistake counts and the index tie rule, including for
   an empty validation set. [ChipMeasure](DNF/ChipMeasure.lean) instruments
   assembly. [ChipTotal](DNF/ChipTotal.lean) proves that, starting from the
   candidate expressions, construction, validation and one prediction take
   at most `t` syntax and wire visits, or `t*(t+1)` with sequential probes.
   `Verified.Access.combined` adds the schedule cost to the first bound
   and proves a total of at most `2*t`.

The uniform proof above generates [serialized chips](DNF/UniformChip.lean)
directly. The executable rational and stored-program versions share its
statistical specification and have their own counters as described here.
