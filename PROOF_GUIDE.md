# Checking the paper against the Lean proofs

Open *Efficient Agnostic Learning of DNFs with Queries* beside this guide.
Choose a result below. **The first Lean link in each entry takes you to the
statement to read first.** The following links explain the hypotheses, the
proof steps and any differences from the paper. You can do this comparison
without installing Lean.

Page and equation numbers refer to the 43-page `main.pdf`, with the table
of contents on p. 2 and the introduction starting on p. 3. Each entry also
gives the LaTeX label and the source line in `sections/`, except for Appendix B
in `optimality/`. The source links stay inside `lean/` so you can use a
standalone copy with the PDF. Lean names omit the common prefix `DNF.`. If your editor
ignores a line link, search the file for the last part of the name, e.g.
`theorem dnf`.

## Find a result

| Paper | Jump to the proof guide |
| --- | --- |
| §1, pp. 3–7 | [Sampled Cartesian grid](#proposition-41-grid-reconstruction) · [1.1 Agnostic DNFs and CNFs](#theorem-11-agnostic-dnfs-and-cnfs) · [1.2 Realizable circuits](#theorem-12-realizable-circuits) · [1.3 Agnostic circuits](#theorem-13-agnostic-circuits) |
| §§2–3, pp. 8–16 | [Algorithm 1](#following-algorithms-1-and-2) · [Notation and preliminaries](#notation-and-preliminaries) |
| §§4–5, pp. 16–20 | [4.1 Grid reconstruction](#proposition-41-grid-reconstruction) · [5.1 Margin](#corollary-51-margin) · [5.2 Reconstruction criterion](#proposition-52-reconstruction-criterion) |
| §6, pp. 21–24 | [6.1 Reverse expansion](#lemma-61-reverse-expansion) · [6.2 First hit](#lemma-62-first-hit) · [6.3 Disjoint descriptions](#lemma-63-disjoint-descriptions) |
| §7, pp. 24–27 | [7.1 Parity search](#lemma-71-parity-search) · [7.2 Proper parity learning](#corollary-72-proper-parity-learning) · [7.3 Local matching](#lemma-73-local-matching) |
| §8, pp. 28–31 | [8.1 One reconstruction](#lemma-81-one-reconstruction) · [8.2 Switching](#lemma-82-switching) · [8.3 One surviving formula](#lemma-83-one-surviving-formula) · [8.4 Exact signed sum](#lemma-84-exact-signed-sum) |
| §9, pp. 31–34 | [Algorithm 2](#following-algorithms-1-and-2) · [Proofs of 1.1–1.3](#the-three-introductory-theorems) · [9.1 Threshold tradeoff](#theorem-91-threshold-tradeoff) |
| §10, pp. 35–36 | [10.1 Matching parities](#lemma-101-matching-parities) · [10.2 Weighted Fourier sum](#lemma-102-weighted-fourier-sum) · [10.3 Thresholds using parities](#theorem-103-thresholds-using-parities) |
| §11, pp. 36–38 | [11.1 Explicit clauses](#lemma-111-explicit-clauses) |
| Appendices, pp. 40–43 | [A.1 Grid size](#proposition-a1-grid-size) · [B.1 Global Fourier approximation](#proposition-b1-global-fourier-approximation) · [General DNFs via De et al.](#the-general-dnf-bound-from-small-bias) |

**First visit:** [Read a Lean statement](#reading-a-lean-statement) →
[work through 1.1](#theorem-11-agnostic-dnfs-and-cnfs) →
[check the machine and costs](#checking-the-machine-and-costs).
For a short proof with no algorithm, try [Lemma 6.2](#lemma-62-first-hit).
To run Lean yourself, go to [Run the checks](#run-the-checks).

**How the main proofs fit together.** Start with the kind of label in the theorem:

* **Arbitrary labels (1.1 and 1.3).** [Lemma 8.1](#lemma-81-one-reconstruction)
  controls two quantities on one grid: correlation with the comparator and
  the increase of a convex potential. [Proposition 5.2](#proposition-52-reconstruction-criterion)
  uses both, repeatedly, to compete with the best comparator. For circuits,
  [Lemma 8.3](#lemma-83-one-surviving-formula) first removes the extra layers.
* **Labels computed by a circuit (1.2).** Write the top gate as a threshold.
  Use either [descriptions](#theorem-91-threshold-tradeoff) or
  [parities](#theorem-103-thresholds-using-parities) to preserve correlation
  with the threshold score. The margin lets [Corollary 5.1](#corollary-51-margin)
  turn one grid per trial into a classifier.
* **Both routes** choose a winner on fresh validation examples. To check
  which queries and computations are charged to that learner, follow the
  [machine checklist](#checking-the-machine-and-costs).

## Reading a Lean statement

1. Start at `theorem`. In `(hs : 1 ≤ s)`, `hs` names the hypothesis
   $s\ge 1$. The colon after the parameters introduces the conclusion.
   The proof usually starts with `:= by` or `:=` followed by another
   theorem's name. Within the statement, `let U := ...` defines shorthand.
   Nearby `variable` lines can supply more parameters. `#check` shows them.
2. A `def` gives the meaning of a name. A `structure ... : Prop` lists facts
   that must **all** hold. For example, if `h` proves a structure with a
   field `success`, `h.success` is a proof of that fact.
3. `∀` means “for every”, `∃` means “there exists”, `→` means “implies”
   between propositions, `∧` means “and”, and `¬` negates a statement.
   `fun h => ...` describes a function of `h`, often the event inside a
   probability. `Nonempty T` says a witness of type `T` exists.
   `ℕ`, `ℚ` and `ℝ` mean natural, rational and real numbers. In a pair
   or a conjunction, `.1` selects the first part and `.2` the second.
4. In VS Code with the Lean extension, open **`lean/`** as the project.
   Hover for types, use **Go to Definition** (F12) on a name, and use
   **Go Back** to return. Place the cursor after a proof step to see the
   remaining goal in Lean's Infoview. `exact` supplies a proof, `apply`
   reduces the goal to hypotheses, and `rw` substitutes an equality.

### Run the checks

With [elan](https://github.com/leanprover/elan) installed, run in `lean/`:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Smoke.lean
```

`lake build` checks the imported development. [Audit.lean](Audit.lean#L8)
prints the axioms used by the paper statements and the
[additional Appendix B argument](Audit.lean#L77). Its [last block](Audit.lean#L305)
checks the axiom dependencies of **every imported DNF theorem**, including
private ones. For this version the final message is:

```text
Checked 6020 theorem declarations from 255 modules. Axioms: [propext, Quot.sound, Classical.choice]
```

An unexpected axiom, including `sorryAx`, fails the audit. [Smoke.lean](Smoke.lean)
exercises small executable examples. A successful build and audit establish
that Lean accepts the proofs under those axioms. The human check is whether
the definitions, quantifiers and bounds express the intended paper claims.

To inspect one result, save this as `Check.lean` next to `lakefile.toml`
and run `lake env lean Check.lean`. The first two commands show theorem
types, the next two expand definitions, and the last one lists axioms.

```lean
import DNF

#check DNF.Certified.dnf
#check DNF.Uniform.paper .dnf
#print DNF.Uniform.Request.Theorem
#print DNF.Results.Competitive
#print axioms DNF.Uniform.paper
```

To check a different result, copy its first linked declaration and prepend
`DNF.`. For instance, `#check DNF.Pattern.first_hit` shows Lemma 6.2.
Use `#check @DNF.Cartesian.grid` to include implicit arguments.

## Notation and preliminaries

| Paper | How to read Lean |
| --- | --- |
| $x\in\{0,1\}^n$ | [`Restriction.Word`](DNF/Restrictions.lean#L60) is `Fin n → Bool`. `Fin n` indexes from **0** through `n−1`. A set of coordinates can also be encoded by its membership word. |
| Formula, indicator, sign | [`Circuit.Pred`](DNF/Layers.lean#L12) is a predicate on words. `Circuit.bit f` is its 0/1 indicator; `Circuit.signed f` is twice that indicator minus one. [`sgn`](DNF/Law.lean#L192) takes zero to $+1$. |
| $y(x)=\mathbb E[Y\mid x]$, hypothesis $H$ | [`Score` and `Hyp`](DNF/Sampling.lean#L102) package a function with a proof that it lies in $[-1,1]$ or takes only signs, respectively. `.val` gets the function; `.property` gets the proof. |
| Expectation and probability | [`Law`](DNF/Law.lean#L18) represents a distribution by its expectation operator. `μ.avg f` is $\mathbb E_\mu f$; [`Law.prob`](DNF/Law.lean#L97) averages an event indicator. [`Law.bind`](DNF/Law.lean#L35) samples and continues, `map` transforms a sample, and [`Law.iid`](DNF/Sampling.lean#L20) draws independent copies. |
| Correlation, average absolute error, risk | [`corr`, `l1`, `risk`](DNF/Law.lean#L187) use the uniform cube. [`disagreement`](DNF/Results.lean#L10) proves (4): `risk y.val h.val` equals the probability of a mistake on a fresh labeled example. |
| A restriction $\sigma$ | [`Restriction.Mask`](DNF/Restrictions.lean#L61) uses `none` for a star. In `f ∘ complete r`, [`complete`](DNF/Reverse.lean#L11) overwrites the fixed bits. Unused coordinates still belong to the ambient cube. [`Rate`](DNF/Composition.lean#L48) gives the **free** probability; [`Restriction.law`](DNF/Restrictions.lean#L78) takes the **fixed** probability. [`Rate.combine`](DNF/Composition.lean#L77) multiplies successive free probabilities. |
| Pattern, clause, width | [`Pattern.holds`](DNF/FirstHit.lean#L17) checks the specified bits. A [`cnf`](DNF/Reverse.lean#L55) forbids each listed pattern. [`Narrow`](DNF/Reverse.lean#L59) uses **strict** width `< D`, so width at most $w$ is `Narrow (w+1)`. [`Circuit.Simple`](DNF/Layers.lean#L21) allows either polarity of a width-bounded CNF. |
| $\chi_S$, $\widehat f(S)$ | Use [`Walsh.cube`](DNF/Fourier.lean#L52), [`Walsh.hat`](DNF/Fourier.lean#L74), [`Walsh.inverse`](DNF/Fourier.lean#L89) and [`Walsh.parseval`](DNF/Fourier.lean#L105). The two equalities in (5) are [`Local.slice_hat`](DNF/Projection.lean#L53) and [`Local.slice_square`](DNF/Projection.lean#L76). |
| Validation, (6) | [`Law.validation`](DNF/Concentration.lean#L113) bounds the probability **any** candidate's estimate is inaccurate. [`select_bound`](DNF/Validation.lean#L64) accounts for the two estimation errors when choosing a winner. |
| $\pi(x)$, $U$, $L$, $R$ | [`Params.bits` and `up`](DNF/Parameters.lean#L10) give the least nonnegative bit exponent covering $x$ and its power of two. [`Agnostic.U`](DNF/Agnostic.lean#L101) uses $2s/\varepsilon$; [`Cost.L`](DNF/LearnerBounds.lean#L34) uses $2s$. [`Cost.lg`](DNF/Counts.lean#L15) is $\lceil\log_2(x+1)\rceil$; `lg L` plays the role of $R=\log_2(2+L)$ up to constant factors. |

**Circuits.** Read [`Circuit.Computes`](DNF/Circuits.lean#L191) with
[`Circuit.DAG.Valid`](DNF/Circuits.lean#L80). Gates have strictly earlier
predecessors and direct literal inputs. Output rank `< h` means depth at
most $h$. [`Circuit.computes_iff`](DNF/Polarity.lean#L45) explains why `s`
slots express an upper bound; [`Circuit.SignedDAG.push`](DNF/Polarity.lean#L75)
handles internal negations with two polarities per gate. The paper's $m_h$
is [`Circuit.positions`](DNF/Circuits.lean#L194), and $\ell_h$ is
[`Switch.residualDepth`](DNF/Switching.lean#L105) applied to $m_h$.

## The three introductory theorems

### Theorem 1.1: Agnostic DNFs and CNFs

**p. 5, (1); proof pp. 31 and 33** · `thm:dnf` · `results.tex:67`, `agnostic.tex:70`

Start with [`Certified.dnf`](DNF/Certified.lean#L20). Its first conclusion
gives the learner and excess-risk guarantee. Its second bounds the exponent.
For the width variant, [`Certified.width`](DNF/Certified.lean#L26) replaces
the size class by `Simple w` and $U$ by $w+\lceil\log_2(1/\varepsilon)\rceil$.

**1. Check the comparator.** Open [`Agnostic.Size`](DNF/Agnostic.lean#L72).
For `a = true`, `f x` holds when `x` satisfies every clause. For `a = false`,
`f x` holds when `x` violates at least one clause, so `f` is the OR of the
listed patterns. For example, a pattern specifying $x_1=1,x_3=0$ encodes
the term $x_1\land\neg x_3$ or, when forbidden, the clause
$\neg x_1\lor x_3$. `C.length ≤ s` counts the patterns. The same learner
must compete with the best member of the union.

**2. Check the probability.** Follow
[`Certified.AgnosticGuarantee`](DNF/Certified.lean#L12) to
[`Results.Competitive`](DNF/Results.lean#L21). For every label mean `y`,
the bad event is the following, where `C` now names the comparator class:

```text
∃ f, C f ∧ risk y.val (signed f) + ε < risk y.val h.val
```

Read this as “some allowed comparator beats the returned sign by more than
$\varepsilon$.” Its probability is at most $\delta$. Taking the complement
gives the desired simultaneous comparison, hence the bound against OPT.
Only the comparator `f` is required to be in `C`. The output `h` can be
any sign function, as allowed for an improper learner.
The [definition of risk](DNF/Law.lean#L189) already averages over a new
example. The outer probability is over training, including the oracle replies.
[`Agnostic.optimal`](DNF/Learning.lean#L110) picks a minimizer over the
finite set of Boolean functions before applying the fixed-comparator bound.
There is no factor for the number of formulas in the failure probability.

**3. Follow the error budget.** In [`Agnostic.dnf`](DNF/Agnostic.lean#L128),
[`Agnostic.trim_size`](DNF/Agnostic.lean#L76) and [`Agnostic.tail`](DNF/Agnostic.lean#L102)
spend at most $\varepsilon/2$ at width $U+2$. The width-only proof
[`Agnostic.width_opt`](DNF/Learning.lean#L130) skips truncation. Both use
[`Circuit.dnf_before`](DNF/One.lean#L106) with weight 3 and zero remainder.
In [`Agnostic.guarantee`](DNF/Agnostic.lean#L24), look for `have ok`:
[Lemma 8.1](#lemma-81-one-reconstruction) supplies both inequalities of
[Proposition 5.2](#proposition-52-reconstruction-criterion). Reconstruction
and validation together spend the remaining $\varepsilon/2$.
[`Agnostic.transfer`](DNF/Agnostic.lean#L64)
adds the two losses.

**4. Recover (1).** For the parameters in (32), read
[`Params.width`](DNF/Parameters.lean#L62) for $D$,
[`Agnostic.blocks` and `Agnostic.amt`](DNF/Agnostic.lean#L107) for $b,u$,
and [`Cost.agnE`](DNF/LearnerBounds.lean#L21) for the exponent $E$.
[`Cost.agnostic_exponent`](DNF/Scaling.lean#L127) bounds the grid work and
the cost of enumerating descriptions together. Write $a=\lceil\log_2(1/\varepsilon)\rceil$.
The second conjunct in `Certified.dnf` says
`E * lg U ≤ coeff 0 3 * U * (lg U + a)`. Divide by the positive `lg U`.
This gives $E=O(U(1+a/\log_2(2U)))$. The uniform theorem allows one
extra bit in $U$ for rounding. See the [two growth inequalities](DNF/UniformExponents.lean#L23)
and the [cost calculation](#checking-the-machine-and-costs).

**5. Check the actual learner.** [`Run.dnf_eq`](DNF/RunLearners.lean#L98)
and [`Run.width_eq`](DNF/RunLearners.lean#L103) prove
[`Run.Learner.Correct`](DNF/RunBatch.lean#L22): the query count, marginal
uniformity and equality of output distributions. For the entire chain, open
[`Results.dnf`](DNF/Results.lean#L35) where risk and resources meet, then
[`Verified.dnf`](DNF/Verified.lean#L67) or [`Verified.width`](DNF/Verified.lean#L74)
for the executable guarantees.
Use `Uniform.paper .dnf` or `Uniform.paper .width` for the uniform result.
The public field `s` holds the term or clause bound, or the width, respectively.

**A check you can run.** Append this to [the `Check.lean` example](#run-the-checks). It asks Lean
for one machine with the time, query and explicit DNF/CNF risk guarantees
together. The final line identifies the four fields that prove them.

```lean
open DNF DNF.Uniform

example : ∃ M : Machine, ∃ k : ℕ, ∀ p : Request, Request.Valid .dnf p →
    let E := p.encode.exponent .dnf
    p.Growth .dnf E ∧
    Public.Guarantee M .dnf p.encode (p.time .dnf E k) ∧
    (p.encode.learner .dnf).queries ≤ p.queries .dnf E ∧
    ∀ y, (p.encode.distribution .dnf M y).prob (fun h =>
      ∃ f, Agnostic.Size p.s f ∧
        risk y.val (Circuit.signed f) + p.ε < risk y.val h.val) ≤ p.δ := by
  obtain ⟨M, k, run⟩ := DNF.Uniform.paper .dnf
  refine ⟨M, k, ?_⟩
  intro p hp
  have h := run p hp
  exact ⟨h.growth, h.execution, h.queryBound, h.success⟩
```

### Theorem 1.2: Realizable circuits

**p. 6, (2); proof p. 34** · `thm:main` · `results.tex:83`, `realizable.tex:30`

Start with [`Certified.main`](DNF/Certified.lean#L67). Call the paper depth
$d_{\rm paper}$. Lean's `d` is $d_{\rm paper}-3$: `Certified.main n 0`
is the depth-three case. [`Certified.RealizableGuarantee`](DNF/Certified.lean#L40)
bounds the probability that risk exceeds $\varepsilon$ when the target
itself is the sign of an allowed circuit.

1. [`Circuit.top`](DNF/Separator.lean#L86) writes the output AND or OR as a
   margin-one separator of children of depth at most `d+2`, with weight
   at most $2s+3$. [`Realizable.main`](DNF/Learning.lean#L93) proves
   success on either branch.
2. Inspect [`Realizable.costs`](DNF/Learning.lean#L77) and
   [`Realizable.algorithm`](DNF/Learning.lean#L85). **The order is reversed
   from (2):** `c.1` uses descriptions ([9.1](#theorem-91-threshold-tradeoff));
   `c.2` uses parities ([10.3](#theorem-103-thresholds-using-parities)).
   The comparison uses only public inputs. [`Uniform.realizable`](DNF/UniformLearners.lean#L99)
   bounds the branch actually selected.
3. [`Cost.minimum`](DNF/Minimum.lean#L132) bounds the **same** `E = min c.1 c.2`
   twice. The first bound gives $O_d(UL^{d_{\rm paper}-2})$. In the second,
   `z^8 ≤ (2^72)^8 * A d * L` gives $z=O_d(L^{1/8})$. Divide by `lg L` to
   get $O_d(U(L^{d_{\rm paper}-2}/R+L^{1/8}\log_2(2U)))$.
   [`Cost.polynomial_size`](DNF/Regimes.lean#L94) clears the $\log\log n$
   denominator in the stated specialization.

Finish with [`Run.realizable_eq`](DNF/RunLearners.lean#L142),
[`Verified.main`](DNF/Verified.lean#L131) and `Uniform.paper .main`
([success](DNF/UniformResults.lean#L21), [both bounds](DNF/UniformExponents.lean#L26)).

### Theorem 1.3: Agnostic circuits

**p. 7, (3); proof pp. 31 and 33** · `thm:agnostic-ac` · `results.tex:115`, `agnostic.tex:84`

Start with [`Certified.agnostic_ac`](DNF/Certified.lean#L32). Here `d`
is $d_{\rm paper}-2$. The comparator is `Computes s (d+2)`, and the
exponent contains `U^(d+1)`, exactly the paper's $U^{d_{\rm paper}-1}$.

1. [`Circuit.reduce_width`](DNF/Circuits.lean#L206) gives a layered
   approximation with disagreement at most $s2^{-w}$. The paper searches
   over powers of two; Lean uses the explicit width
   [`Agnostic.wide`](DNF/Widths.lean#L10), $1024(d+1)^2(U+1)$.
   [`Agnostic.slack`](DNF/Widths.lean#L95) checks the second inequality
   in (33) for this choice.
2. In [`Agnostic.circuits`](DNF/Agnostic.lean#L137), [Lemma 8.3](#lemma-83-one-surviving-formula)
   supplies weight 3 with remainder at most $2^{-u}$. From here the proof
   uses the same two half-error allowances as 1.1.
   [`Agnostic.circuit_opt`](DNF/Learning.lean#L137) makes the comparison
   simultaneous over the class.
3. [`Run.agnosticAC_eq`](DNF/RunLearners.lean#L109) and
   [`Verified.agnostic_ac`](DNF/Verified.lean#L81) connect the implementation.
   Use `Uniform.paper .ac` ([success](DNF/UniformResults.lean#L20),
   [growth](DNF/UniformExponents.lean#L25)). In particular, an agnostic
   depth-three request has `d = 1`.

**Other claims in the introduction.** For the examples on pp. 3–6 see
[decision trees as DNFs](DNF/Decision.lean#L74), [their Fourier bound](DNF/Decision.lean#L119),
[the paired-variable lower bound](DNF/Decision.lean#L177),
[uniform estimation](DNF/Examples.lean#L42), [width elimination](DNF/Weak.lean#L65),
[Jackson's correlation bound](DNF/Weak.lean#L40) and [the weak learner](DNF/Examples.lean#L154).
For the paper's column of Table 1, see [`Cost.inverse_polylog`](DNF/Regimes.lean#L116),
[`Cost.inverse_polynomial`](DNF/Regimes.lean#L106) and `Cost.polynomial_size`
above. For the calculations on p. 7, see [`Walsh.entropy_tail`](DNF/Tails.lean#L69)
and [`Walsh.moment_tail`](DNF/Tails.lean#L109). They take the relevant
numerical bounds as hypotheses. For the Fourier comparison on pp. 5–7, set
$a=1$ in [the general DNF argument](#the-general-dnf-bound-from-small-bias)
and [Proposition B.1](#proposition-b1-global-fourier-approximation).
The latter also gives the agnostic regression and learner output bounds.

## Checking the machine and costs

The paper uses “cost” for several claims at once. Start at
[`Uniform.paper`](DNF/UniformPaper.lean#L80). It says: fix a **family**;
there exist **one machine and one polynomial degree** that work for
**every valid request**. The machine is chosen before $n,s$, depth,
accuracy, confidence, random bits or labels. Read the four fields of
[`Uniform.Request.Theorem`](DNF/UniformPaper.lean#L69) with this checklist:

| What to verify | Where to look |
| --- | --- |
| Is this the paper's class and success event? | `success` unfolds to [`Uniform.Success`](DNF/UniformResults.lean#L15). Choose the matching branch. It tests the [distribution of the machine's output](DNF/UniformResults.lean#L63) at the **requested** parameters. |
| Is it the same learner as in the risk proof? | `execution` is a [`Uniform.Public.Guarantee`](DNF/UniformResults.lean#L77). Its `law` field equates whole distributions on functions. [`Uniform.Public.Valid.spec`](DNF/UniformResults.lean#L40) invokes the relevant `Verified` theorem; [`Uniform.Machine.Implements.law`](DNF/UniformMachine.lean#L69) connects training to machine output. |
| Are all queries fixed in advance? | In [`Uniform.Machine.Implements`](DNF/UniformMachine.lean#L50), `schedule` computes lengths and `batch` checks every address. `prepare` sees the seed and public input. Only `train` receives replies. `execution.marginal` tests each position against every real function on the cube. Different positions may be correlated. |
| How many labels are requested? | `execution.exactCount` refers to [`Uniform.Public.calls`](DNF/UniformBounds.lean#L9), including repeated positions and validation. `queryBound` compares this with [`Uniform.Request.queries`](DNF/UniformPaper.lean#L17) at the requested tolerances. |
| Is prediction deterministic and query-free? | `execution.program.correct` and `.circuit` cover **every** seed, reply vector and test word. [`Uniform.Machine.evaluate`](DNF/UniformMachine.lean#L45) takes the stored output, dimension and word. See the [serialized length](DNF/UniformIO.lean#L62) and [ordinary gate count](DNF/UniformIO.lean#L70). |
| Does time cover the whole computation? | `execution.total` bounds [`Uniform.Machine.total`](DNF/UniformIO.lean#L99), including preprocessing, batch generation, training, one prediction, coins, oracle traffic and serialized inputs and outputs. The inequality holds even on unsuccessful runs. |
| How is the paper's exponent obtained? | `growth` uses [`Uniform.Request.Growth`](DNF/UniformExponents.lean#L17). Match the family with its row there and substitute into [`Uniform.Request.time`](DNF/UniformPaper.lean#L12). |

**Parameters.** [`Uniform.Request.Valid`](DNF/UniformRequest.lean#L60) lists
the precise conditions. The paper's $s\ge1$ and $0<\varepsilon,\delta\le1/2$
fit the formal range up to 1. Unused fields can be left at the
[defaults](DNF/UniformRequest.lean#L45). [`Uniform.Request.encode`](DNF/UniformRequest.lean#L57)
rounds $\varepsilon,\delta$ down to reciprocal powers of two and $W$ up
to a power of two. These are the finite numbers supplied to the machine.
Rounding in this statement specifies the input encoding; the machine
receives [binary integers and rational pairs](DNF/UniformInput.lean#L29).
[`Uniform.Request.Valid.success`](DNF/UniformRequest.lean#L88) transfers the
guarantee back. The [rounding estimates](DNF/UniformRequest.lean#L93) add
at most one bit to $U$ and two to the tradeoff precision.

**Time versus queries.** Except for parity, the time bound is
`(Cost.allowance n E δ + 2)^k`. Open [`Cost.allowance`](DNF/Budgets.lean#L36):
its exponential factor is $2^{122880E+64}$ and the rest is polynomial in
$n$ and the bit count of $1/\delta$. A fixed `k` preserves that form.
[`Arithmetic.bound`](DNF/KernelBounds.lean#L11) is the separate query
allowance. [`Cost.charge`](DNF/Arrays.lean#L14) is
$bu+k\lceil\log_2(2k)\rceil$; **here** $k$ is the description length.
For `.trade` and `.sparse`, `queries` uses only the $bu$ part.

**What the different proofs certify.** `Certified` uses real parameters
and a [device for fixed public parameters](DNF/Work.lean#L56).
[`Verified.Access`](DNF/Verified.lean#L12) connects rational executable
learners to counts, statistical guarantees and generated predictors. To
inspect the outputs directly, see [rational programs](DNF/Output.lean#L40)
and [stored Boolean circuits](DNF/ChipOutput.lean#L44). The uniform proof
uses finite [bit-stack and pointer programs](DNF/Uniform.lean#L76);
[`Uniform.Fast`](DNF/Uniform.lean#L146) requires a single program over its
input domain. Follow [`Uniform.Public.training`](DNF/UniformInput.lean#L133)
to [`Uniform.Public.allInputs`](DNF/UniformResults.lean#L113) for arbitrary rational bit
lengths and [`Uniform.Public.endToEnd`](DNF/UniformResults.lean#L122) for compact inputs.
This is a time proof in that model. The existential machine is not extracted
as a Lean executable, and these bounds do not measure wall-clock speed.

## Following Algorithms 1 and 2

Algorithm 1 (p. 11, `overview.tex:121`) gives the deterministic-label
overview. Its lines 1–4 correspond to lines 1–9 of Algorithm 2, lines
5–9 to 10–15, and lines 10–12 to 16–18. With deterministic labels,
averaging repeated replies gives the same value as one reply.

**Algorithm 2 (p. 32, `agnostic.tex:9`).** Start at
[`Run.dnf`](DNF/RunLearners.lean#L61) and follow one trial down this table.
The `Run` definitions operate on rational data. A theorem ending in `_eq`
typically relates that computation to the mathematical definition.

| Algorithm 2 lines | Open these lines | What to check |
| --- | --- | --- |
| 1–3: Parameters | [`Schedule.agnostic`](DNF/Public.lean#L40) → [`Run.agnostic`](DNF/RunLearners.lean#L54) | `L` here is $\lambda$. `L^2` is both the number of grids per trial and the number of labels per grid position. The [batch formula](DNF/Arrays.lean#L78) counts both factors and the held-out sample. |
| 4–9: Fix the batch | [`Run.Learner`](DNF/RunBatch.lean#L10) → [`Run.pointsAt`](DNF/RunTraining.lean#L50) → [`Run.addresses`](DNF/RunBatch.lean#L93) | `(prepare z).1` lists all training and validation addresses; `(prepare z).2` waits for replies. [`Run.Procedure.grid_law`](DNF/RunGrid.lean#L88) checks the distribution of the partition and tapes. |
| 9–11: Sample and reuse labels | [`Oracle.oracle`](DNF/Transcript.lean#L41) → [`Oracle.transcript`](DNF/Transcript.lean#L75) → [`Run.table`](DNF/RunBatch.lean#L59) | Replies are independent at **every position**, even repeats. Within a trial the learner averages the labels at the first occurrence of a point and reuses that average. [`Oracle.independent`](DNF/Fresh.lean#L110) separates trials and validation. |
| 12–15: Update scores, (20) | [`Run.Procedure.advance`](DNF/RunGrid.lean#L161) → [`Run.Procedure.history_eq`](DNF/RunGrid.lean#L186) | The stored score after $i$ rounds is normalized: multiply by $i$ to get $V_i$. Thus the next array contains $(i\,u+f)/(i+1)$ for stored score $u$. [`Batch.depends`](DNF/Batch.lean#L54) and [`Oracle.defer`](DNF/Oracle.lean#L131) justify reading only queried entries of the ideal table. |
| 16–17: Pick a round and threshold | [`Run.rounded`](DNF/RunTraining.lean#L53) → [`Run.rounded_eq`](DNF/RunTraining.lean#L86) | The zero-based index is $a_i-1$. [`Oracle.exact_round`](DNF/Cuts.lean#L79) identifies the finite uniform threshold law on the prediction mesh. |
| 18: Select and return | [`Run.select_eq`](DNF/RunBatch.lean#L40) → [`Run.multi_correct`](DNF/RunLearners.lean#L42) → [`Uniform.PoolData.winner`](DNF/UniformJudge.lean#L148) | Validation chooses a minimum-error candidate with fixed tie breaking. The returned predictor needs no labels or randomness. |
| 19–23: `Eval`, (13) | [`Run.Procedure.compute`](DNF/RunGrid.lean#L43) → [`Run.Procedure.calc_eq`](DNF/RunGrid.lean#L108) → [`Run.grid_correct`](DNF/RunGrid.lean#L144) | The head of the list is the **last** direction evaluated. Recursive calls use the remaining directions; the same tape is reused across parallel lines. |
| 24–33: `Line`, find candidates | [`Run.localLine`](DNF/RunFinders.lean#L126) → [`Run.descriptions`](DNF/RunFinders.lean#L91) → [`Run.localLine_eq`](DNF/RunFinders.lean#L129) | Find `recover` for parity search, `book` for decoded tests, `applyWire` for variable assignment and `character` for the parity multiplier. See [7.3](#lemma-73-local-matching) for the parameter choices. |
| 34–37: `Line`, update | [`Run.Finder.loop`](DNF/RunLine.lean#L64) → [`Run.Finder.loop_eq`](DNF/RunLine.lean#L81) | `y` is the half-residual. `minimum` on the negative absolute estimate finds the largest magnitude. Then come the $3\gamma/4$ stop test and clipped update. |

**Why is the round index already in the seed?** The round and threshold
are independent of the labels. [`Run.Sequence`](DNF/RunTraining.lean#L47)
includes them from the start. Lean still requests the entire batch but
computes only the prefix of rounds needed for the selected score.
[`Batch.state_law`](DNF/Batch.lean#L70) and
[`Run.sequence_law`](DNF/RunTraining.lean#L69) give the distribution checks.

**Why some numbers differ.** Lean uses [integer sample counts](DNF/Parameters.lean#L66)
with [base-two upper bounds on natural logs](DNF/LineProgram.lean#L167).
[`Update.rounds`](DNF/LineProgram.lean#L162) allows one extra stage on a line.
The implementation pads every block to the ambient dimension, then averages
over [independent assignments to the unused bits](DNF/PaddedGrid.lean#L70).
The extra line-accuracy bit `3*u+1` in
[`Reduction.machine`](DNF/Reconstruction.lean#L63) pays for this projection.
The same grid values are reused for those assignments. The agreement proofs
refer to these precise variants of the pseudocode.

## Reconstruction and prediction

### Proposition 4.1: Grid reconstruction

**pp. 17–18, (7)–(13)** · `prop:grid` · `grid.tex:9`

Start with [`Cartesian.grid`](DNF/Cartesian.lean#L182). Substitute `s.length`
for $b$ and `H` for $H_P$. Its conclusion is (9). Check the other claims
separately:

| Paper claim | Lean proof and reading cue |
| --- | --- |
| (7)–(8), representation and matching | [`Rep`](DNF/Grid.lean#L33) stores coefficients, tests, remainder and pointwise equality. [`Block.Evidence`](DNF/Grid.lean#L182) allows a distribution of representations for each fixing. `hc` and `he` in `grid` average weight and error over the partition as well. [`Line.Matches`](DNF/Grid.lean#L96) quantifies over **all** tests for one fixed input. |
| (9), correlation error | [`Line.error`](DNF/Grid.lean#L103) charges $\eta A+2E$ for successful matching and $2H_P\eta$ for failure. [`Block.step_corr`](DNF/Grid.lean#L196) averages over fixings. [`Cartesian.correlation`](DNF/Cartesian.lean#L135) sums over directions. |
| (10)–(11), potential | [`Potential.ofConvex`](DNF/Convex.lean#L9) assumes a bounded derivative and derives the tangent inequality and monotonicity from convexity. [`Line.potential`](DNF/Grid.lean#L113) applies [calibration](DNF/Grid.lean#L99) to that derivative. [`Cartesian.convex_grid`](DNF/Cartesian.lean#L198) gives $3ab\eta$. |
| (12)–(13), evaluation | Compare [`Cartesian.ideal`](DNF/Cartesian.lean#L29) with [`Cartesian.eval`](DNF/Cartesian.lean#L63). [`Cartesian.nonadaptive`](DNF/Cartesian.lean#L97) proves equality from the stored array, for a [partition](DNF/Cartesian.lean#L17). [`Cartesian.safe`](DNF/Cartesian.lean#L33) gives bounded output. |
| Access and work | [`Cartesian.queries`](DNF/Cartesian.lean#L41) counts $\kappa^b$ **positions**, possibly repeated. [`Cartesian.calculation_count`](DNF/Cartesian.lean#L48) gives at most $b\kappa^b$ line calls for $\kappa\ge1$. [`Cartesian.uniform_address`](DNF/Cartesian.lean#L108) transfers marginal uniformity from the line sites. |

**Same reconstruction.** In `grid` and `convex_grid`, compare the expression
`reconstruct μ blocks s`. Both inequalities concern that same distribution.
Lean proves them separately, so each needs only its own success event.
[Lemma 7.3](#lemma-73-local-matching) supplies both on one event.

**Connection to §§1.3–1.4.** The related work on p. 7 describes how
Servedio–Tan (2017, Lemma 3) and Chen et al. (ITCS 2027, §6.1) run separate
learners for different fixings of the variables outside a random free set.
To see how the Cartesian grid introduced on p. 5 combines predictions,
follow one input `x` through
[`Cartesian.eval`](DNF/Cartesian.lean#L63). Each recursive prediction becomes
an entry of the next line's data. In [`Cartesian.nonadaptive`](DNF/Cartesian.lean#L97),
the grid addresses use `x₀` and the conclusion holds for **every** `x`,
even if none of its block assignments were sampled. In
[`Cartesian.correlation`](DNF/Cartesian.lean#L135), the induction changes the
predictions while keeping `P` fixed. This is why one can add the losses
over blocks. The proof uses no guarantee from either earlier learner.

**Independence check.** [`Cartesian.draw`](DNF/Cartesian.lean#L25) samples
one fresh tape per direction. The previous directions determine the input
to that tape. This is why a guarantee for a fixed input suffices, even
though parallel lines share a tape. [`Cartesian.reconstruct`](DNF/Cartesian.lean#L175)
takes no comparator or representation as input.

### Corollary 5.1: Margin

**p. 18, (14)–(15)** · `cor:margin` · `margin.tex:18`

Start with [`margin`](DNF/Validation.lean#L131). Its `grid` hypothesis is
the conclusion of (9) at $g=Y$ with bound $\varepsilon/16$. Its `hm`
hypothesis is the pointwise margin $YP\ge1$ from (14).

* [`margin_identity`](DNF/Validation.lean#L110) proves the inequality
  needed from (15). [`margin_expected`](DNF/Validation.lean#L123) gives
  expected error at most $\varepsilon/16$ after taking the sign.
* In `margin`, Markov bounds the chance of error above $\varepsilon/4$
  by $1/4$. [`amplify`](DNF/Validation.lean#L81) handles independent trials
  and the common validation sample. `trials` and `sample` each allocate
  $\delta/2$ to failure. [`Threshold.succeeds`](DNF/Threshold.lean#L20)
  supplies the concrete sizes used by both threshold learners.

### Proposition 5.2: Reconstruction criterion

**pp. 19–20, (16)–(21)** · `prop:criterion` · `potential.tex:18`

Start with [`Quadratic.criterion`](DNF/Potential.lean#L217).
`l` is $\lambda$, `l^2` is $T$, `budget` says $8\le\alpha\lambda$,
and `small` says $\rho\le1/(2\lambda^3)$. The conclusion concerns **one
trial in expectation**: excess risk at most $\alpha/4$.

1. [`Quadratic.Accurate`](DNF/Potential.lean#L93) has fields `corr` and
   `pot` for (18) and (19). Round $a$ corresponds to `i+1`. The [state
   definition](DNF/Potential.lean#L65) stores $V_i/i$ for $i>0$ and starts
   at zero. Compare `input` with (20).
2. Check [`Quadratic.derivative`](DNF/Convex.lean#L70) for the clipped
   slope, [`Quadratic.lower`](DNF/Potential.lean#L45) and
   [`Quadratic.upper`](DNF/Potential.lean#L50) for (16)–(17), then
   [`Quadratic.step`](DNF/Potential.lean#L134) and
   [`Quadratic.regret`](DNF/Potential.lean#L153) for the telescoping sum.
   Lean bounds each round index by $T$, so the averaged error term is
   $2T\rho$ in place of $(T+1)\rho$. Both suffice under `small`.
3. [`Quadratic.trial_risk`](DNF/Potential.lean#L177) gives excess $1/\lambda$
   against the sampled table. [`round_risk`](DNF/Sampling.lean#L189)
   preserves expected risk when one threshold is drawn for the whole
   function. [`table_error`](DNF/Sampling.lean#L230) pays for replacing the
   label mean. Finally [`agnostic_validation`](DNF/Validation.lean#L148)
   gives excess $\alpha$ with failure probability at most $\delta$.
   Look for `mark`: Markov's inequality is applied to the risk itself
   because the excess over the comparator can be negative.

**How the hypotheses are used.** `criterion` is the statistical implication.
For (21) with grids, compare the [correlation](DNF/Cartesian.lean#L182) and
[potential](DNF/Cartesian.lean#L198) bounds with `H = 1`. The common bound
in [8.1](#lemma-81-one-reconstruction) allows an extra $2b\eta$ here.
[`Agnostic.guarantee`](DNF/Agnostic.lean#L24) checks that even this bound
fits `small`. [Algorithm 2](#following-algorithms-1-and-2) accounts for
nonadaptive access to the table.

## CNFs under restriction

### Lemma 6.1: Reverse expansion

**pp. 21–22** · `lem:reverse` · `reverse.tex:11`

Start with [`Reverse.reverse_expansion`](DNF/ReverseCount.lean#L164).
Read its four conjuncts in order: equality for every mask and input;
$N_0\le1$; $\mathbb E N_v\le(8epw/D)^v$; and expected length at most
two when $64pw\le D$. The hypotheses include $D\ge2$ and $0<p\le1/2$.

[`Reverse.Atom`](DNF/Reverse.lean#L96) carries the sign proof, a `Narrow D`
test and the number of extra fixings. [`Reverse.expand`](DNF/Reverse.lean#L111)
appends the correction branch with reversed sign.
[`Reverse.identity`](DNF/Reverse.lean#L145) proves exactness.
[`Reverse.number`](DNF/ReverseCount.lean#L134) sums over **list entries**,
so multiplicities survive. For the expectation, follow the generating
function bound [`Reverse.weighted`](DNF/ReverseCount.lean#L83) to
[`Reverse.number_bound`](DNF/ReverseCount.lean#L145).

### Lemma 6.2: First hit

**p. 22** · `lem:firsthit` · `descriptions.tex:7`

Start with [`Pattern.first_hit`](DNF/FirstHit.lean#L91). Its summand is the
uniform probability of [`Pattern.first`](DNF/FirstHit.lean#L80) raised
to $\beta$. The paper assumes $0<\beta<1$; the proof also allows $\beta=1$.
Here $\beta$ is the probability of **fixing** a coordinate.

For a width bound $t$, call the probabilities $a_i$. The claim is
$\sum_i a_i^\beta\le(2/\beta)^t$. In the `calc` block, look for three steps.
[`Restriction.projection`](DNF/Restrictions.lean#L140) bounds $a_i^\beta$
by the probability that some completion has first hit $i$.
[`Pattern.decode`](DNF/FirstHit.lean#L86) makes $i$ the first forced hit
after filling its free positions. [`Pattern.fill_bound`](DNF/FirstHit.lean#L54)
charges at most $(2/\beta)^t$ for that change. The first forced hits are
disjoint, so their probabilities sum to at most one.

### Lemma 6.3: Disjoint descriptions

**pp. 23–24** · `lem:describe` · `descriptions.tex:41`

Start with [`Naming.describe_first`](DNF/Appearance.lean#L153). For
$D\ge1$ and $u\ge16D$, read its conclusions as: at most $2^u$ tests;
each has a short description, width at most $D$ and at most
[$k=2^{36D}u$](DNF/Paths.lean#L14) named variables; pairwise disjointness;
pointwise underapproximation; and average loss at most $2^{-u}$.

* **What is short?** [`Naming.History`](DNF/Appearance.lean#L36) charges
  the literals written by both `forbid` and `hit`, preserving names in
  order of first appearance. `FirstUse` ends with `stop`.
  [`Naming.FirstUse.encoded`](DNF/Appearance.lean#L105) puts the resulting
  test in the learner's finite dictionary. The expanded CNF can be longer.
* **Where are the counts?** [`Description.partition`](DNF/Paths.lean#L151)
  constructs a cover. [`Description.Cover.moment`](DNF/Disjoint.lean#L59)
  applies the projection and filling argument of 6.2 directly to the
  terminal patterns at $\beta=1/4$. Their separation replaces the paper's
  explicit traversal order. [`Description.Cover.few`](DNF/Disjoint.lean#L86) and
  [`Description.Cover.loss`](DNF/Disjoint.lean#L100) bound the kept count and discarded mass.
  [`Description.disjoint_descriptions`](DNF/Disjoint.lean#L149) works for
  any allowed order; [`Naming.describe`](DNF/Regions.lean#L50) adds the
  literal count and width proof.

## Finding and matching tests

For the stand-alone value-access results, open
[`Access.Implemented`](DNF/Access.lean#L24) once. Its first clause is
marginal uniformity. The remaining clauses give fair-bit sampling,
address circuits and an evaluation program with input precision `d`.
[`Access.LineProgram`](DNF/Access.lean#L66) and
[`Access.GridProgram`](DNF/Access.lean#L78) specialize this to a line and a
grid. The complete learners have the additional [uniform machine proof](#checking-the-machine-and-costs).

### Lemma 7.1: Parity search

**pp. 24–25** · `lem:bucket` · `implementation.tex:9`

Start with [`Access.bucket`](DNF/BucketAccess.lean#L46). Lean's `n` is the
paper's line dimension $k$. The first two bounds count queries and output
slots; `Implemented` covers access and work. To see the polynomial bounds,
read `l`, `p`, `s` as bit counts for $L+1$, $1/\theta$, $1/\xi$.
`over n` is logarithmic in the number of bits needed to index a coordinate.
Thus even $2^{2\cdot\mathrm{over}(n)}$ is polynomial in $\log(2+n)$.
The last bound says the
probability of [`Bucket.missing`](DNF/Search.lean#L146) is at most $\xi$.
That event contains an **existential** over supports of size at most $L$
with coefficient magnitude at least $\theta$. Thus one successful list
contains all of them; it may contain other supports too.

For the proof, follow [`Bucket.bucket_identity`](DNF/Buckets.lean#L72),
[`Bucket.squared_error`](DNF/Buckets.lean#L93), the [decoder](DNF/Decode.lean#L96),
[`Bucket.single`](DNF/Search.lean#L83) and [`Bucket.find_short`](DNF/Search.lean#L220).
[`Access.records`](DNF/BucketAccess.lean#L23) explains the inclusion flag
and incidence vector. [`Run.list_eq`](DNF/RunSearch.lean#L133) identifies
the rational implementation with the search.

### Corollary 7.2: Proper parity learning

**p. 25** · `cor:agnostic-parities` · `implementation.tex:34`

Start with [`Cost.parity_work`](DNF/Work.lean#L70). Look for two separate
claims: [`Law.Supports`](DNF/Oracle.lean#L35) applied to `Parity.output signed r`
guarantees a proper output, and the failure event compares with every
allowed parity. In [`Parity.parity`](DNF/ParityLearner.lean#L14), set
`signed` to `false` for ordinary parities and `true` to allow both signs.
Set $r=n$ for all parities.

1. [`Parity.single_list`](DNF/ParityLearner.lean#L81) handles stochastic
   labels by averaging repeated draws and searching the table at
   $\varepsilon/4$. It recovers supports heavy at $\varepsilon/2$ for the
   true label mean. This is an alternative to the paper's variance calculation.
   [`Parity.train_batch`](DNF/Proper.lean#L38) restricts the table to queried points.
2. [`Parity.fallback_ok`](DNF/ParityLearner.lean#L145) finds a missing
   short support when one exists by testing the empty support and
   [one-coordinate extensions](DNF/ParityLearner.lean#L136) of recovered
   supports. [`Parity.competitive`](DNF/ParityLearner.lean#L185) explains
   why that candidate suffices: on success, all unlisted parities have risk
   within $\varepsilon/4$ of $1/2$. Check [`Parity.proper`](DNF/ParityLearner.lean#L207)
   for membership and [`Parity.proper_opt`](DNF/Proper.lean#L73) for risk.
3. [`Verified.parity`](DNF/Verified.lean#L141) and
   [`Verified.binary_parity`](DNF/ChipOutput.lean#L83) cover executable and
   stored outputs. Use `Uniform.paper .parity` with `s = r`, $1\le r\le n$.
   In [time and queries](DNF/UniformPaper.lean#L12), compare the arguments to
   [`Cost.parityFactor`](DNF/Budgets.lean#L63): time uses $n$, queries use
   $r$ and `dim n` of order $\log(2+n)$. This family has a separate
   polynomial bound even though `Growth` sets `E = 0`.

### Lemma 7.3: Local matching

**pp. 26–27, (22)–(24)** · `lem:local` · `local.tex:5`

Start with [`Access.local_tests`](DNF/Standalone.lean#L36). Use `l` for
$\ell$. The paper's $16\le\ell\le k\le2^{\ell-1}$ implies Lean's
`1 ≤ k`, `k+1 ≤ 2^l`, `l ≤ k`. Read the parenthesis **inside** `¬`:
for each fixed bounded `h`, a good tape satisfies all three clauses.
The first two are (22) for first-use descriptions with $1\le D\le k$ and
ordinary CNFs of literal length at most $k$. The third is (23);
[`Line.Calibrated.interval`](DNF/Regions.lean#L87) specializes it to
nondecreasing maps on $[-1,1]$. The failure probability is at most $2^{-\ell}$.

1. [`Local.listed_all`](DNF/Trials.lean#L136) finds the small subsets.
   [`Local.lost`](DNF/Recovery.lean#L80) controls discarded mass as in (24).
   [`Local.recover`](DNF/Recovery.lean#L120) gets a correlated candidate
   without having to recover the whole unknown variable set.
2. [`Local.successful`](DNF/Local.lean#L46) treats a dictionary violation
   or a failed threshold test. [`Update.Search.solves`](DNF/LineProgram.lean#L207)
   combines independent estimates with [squared-error descent](DNF/Updates.lean#L39).
   [`Local.calibrate`](DNF/Calibration.lean#L109) extends the finite cuts to
   every bounded nondecreasing map. [`Naming.match_first`](DNF/Appearance.lean#L164)
   assembles the joint event.
3. Compare the [integer choices](DNF/Local.lean#L84) with the pseudocode:
   `batch` divides $\ell$ by $\lceil\log_2(k+1)\rceil$, `colors` is twice
   the next covering power of two for $k+1$, and `cutoff` is half the
   step size. [`Local.params`](DNF/Local.lean#L102) verifies the required
   inequalities. The `Precise` clause in `local_tests` sits **outside**
   the success event: the [mesh denominator](DNF/Quantization.lean#L67)
   $2^{2+2\ell}$ applies even on failure. The query bound depends
   exponentially on $\ell$; the evaluation bound allows $2^{O(k\log(2k))}$.

## From circuits to one grid

### Lemma 8.1: One reconstruction

**pp. 28–29, (25)–(30)** · `lem:reduce` · `reconstruction.tex:8`

Start with [`Access.reconstruction`](DNF/Standalone.lean#L56). This is the
place to check **both** error inequalities, the number of values of $g$
and the cost of construction and evaluation. The learner
[`Reduction.program`](DNF/Reconstruction.lean#L67) is specified by `n b u k`.
The comparator and its expansion appear only in the proof.

| Paper | Check in Lean |
| --- | --- |
| (25) | [`Before`](DNF/One.lean#L14) chooses one representation for each mask. [`OnLines`](DNF/Representations.lean#L71) allows additional randomness, as in the paper. `Approx.lines` gives the point-mass case. |
| (26) | In [`Params.setup`](DNF/Parameters.lean#L53) the first argument is the paper's $\beta$. The two free rates are $1/\beta$ and $1/\pi(64w/D)$. [`Reduction.Setup`](DNF/Reconstruction.lean#L54) checks their product is $1/b$. In `Access.reconstruction`, `hb` means $b\le2^u$ and `power` says $b$ is a power of two. |
| (27) | [`Reduction.on_lines`](DNF/Reduction.lean#L73) gives weight $2M2^u$ and error $\xi+2M/2^u$. Put these into (9) with $\eta=2^{-3u}$. [`Reduction.rho`](DNF/Reduction.lean#L81) includes the extra $3b\eta$ for (11). See [`Reduction.random_reconstruction`](DNF/Reconstruction.lean#L83) and [`Reduction.convex`](DNF/Reconstruction.lean#L126). |
| (28) | The first conjunct of `Access.reconstruction` bounds queries by `2^(200*(b*u)+16*dim n)`. The next uses `GridProgram` with `charge b u k`. Only this second cost includes enumerating the descriptions. |
| (29)–(30) | [`Reduction.agnostic_error`](DNF/Reduction.lean#L105) gives $16b/2^u$ for $M=3,H_P=1,\xi\le2^{-u}$. [`Reduction.realizable_error`](DNF/Reduction.lean#L121) gives $8bM/2^u$ for $M\ge H_P\ge1,\xi=0$. |

**Where the two restrictions meet.** [`Reduction.final_step`](DNF/Reduction.lean#L55)
combines [6.1](#lemma-61-reverse-expansion) and the [substitution from 6.3](DNF/Reduction.lean#L15).
[`OnLines.compose`](DNF/Condition.lean#L82) conditions on the combined mask.
This retains the dependence of the first representation on its own mask
while keeping the second restriction fresh.

### Lemma 8.2: Switching

**pp. 29–30, (31)** · `lem:switch` · `switching.tex:6`

Start with [`Switch.mixed`](DNF/Regions.lean#L66). Its nested `Tree`
expression says there is **one** tree of depth at most $j$, and at each
leaf **each** formula has its own tree of depth at most
$a=\lceil\log_2(2m)\rceil$. The negation is the event $J>j$. The bound
is $m(49pt)^j$ for $m,t\ge1$ and $0\le p\le1$.

For the version literally using the least depth, see
[`Switch.depth`](DNF/Trees.lean#L108) and
[`Switch.common_tree`](DNF/Switching.lean#L109).
[`Switch.fixed_complement`](DNF/Switching.lean#L116) permits either
polarity independently. To check the constant 49, follow the reversible
[encoding and weight ratio](DNF/Trace.lean#L144), the
[count of advice strings](DNF/Switching.lean#L48) and
[`Switch.switching`](DNF/Switching.lean#L64).

### Lemma 8.3: One surviving formula

**p. 30** · `lem:one` · `restrictions.tex:19`

Start with [`Circuit.one`](DNF/One.lean#L102). Put `d = h−2`, `m = m_h`
and $p=1/\pi(512w)$. Its `small` condition is $512pw\le1$ and `p.power d`
has free probability $1/\beta$. The output is a `Before` statement for
the **sign**, of weight 3 and remainder at most $(h-2)m_h8^{1-w}$.

[`Circuit.single_ready`](DNF/One.lean#L22) uses a union bound for one
layer. [`Circuit.surviving`](DNF/One.lean#L42) iterates the bound via
[`Circuit.collapse`](DNF/Layers.lean#L146). On success,
[`Circuit.simple_rep`](DNF/One.lean#L66) uses a constant and one CNF with
absolute weights 1 and 2. On failure [`Circuit.simple_before`](DNF/One.lean#L85)
puts the whole sign in the remainder. At depth two there are zero preliminary
rounds.

### Lemma 8.4: Exact signed sum

**p. 31** · `lem:many` · `restrictions.tex:32`

Start with [`many_circuit`](DNF/Learning.lean#L48) for (25) and
[`Circuit.signed_terms`](DNF/Polarity.lean#L98) for the literal list of
signed summands. Here the target is the **indicator** `bit f`. The latter
theorem proves pointwise equality for **every mask**, then bounds expected
list length. This checks exactness directly, even before averaging.

With `d = h−2`, [`Threshold.beta`](DNF/Threshold.lean#L29) is
$\pi(512)\pi(512\ell_h)^{h-2}$. [`Circuit.layered`](DNF/Circuits.lean#L202)
starts with a width-one layer. [`Switch.leaves`](DNF/Moments.lean#L64)
bounds the expected $2^J$ by $1+4m_h$.
[`Circuit.count_layers`](DNF/Many.lean#L67) and
[`Circuit.many`](DNF/Many.lean#L89) give $2(1+4m_h)^{h-1}$ with zero
remainder. This is the expansion used in 9.1.

## Thresholds and the explicit-clause alternative

### Theorem 9.1: Threshold tradeoff

**p. 34, (34)** · `thm:trade` · `realizable.tex:7`

Start with [`Certified.trade`](DNF/Certified.lean#L45). Inspect the promise
[`MarginCircuit`](DNF/Learning.lean#L14) against (14): `none` indexes the
constant, `some i` a child, `bound` charges the entire absolute weight, and
`margin` holds at every input. The number of children is unrestricted.
The learner receives bounds; the separating coefficients are witnesses in
the promise.

1. Set `d = h−2`, $w=\ell_h$, $2\le D\le w$, $W\ge1$.
   [`Threshold.before`](DNF/Threshold.lean#L41) applies 8.4 to each child
   on the same mask. [`approx_linear`](DNF/Representations.lean#L101)
   gives $M=2W(1+4m_h)^{h-1}$ and zero remainder.
2. Compare [`Threshold.blocks` and `amt`](DNF/Threshold.lean#L54) with
   $b=\beta\pi(64w/D)$ and $u=\max(64D,\lceil\log_2(256bM/\varepsilon)\rceil)$.
   [`Threshold.trade`](DNF/Threshold.lean#L61) uses (30);
   $8bM/2^u\le\varepsilon/32$ suffices for [5.1](#corollary-51-margin).
3. Check the two bounds separately: [`Cost.tradeE`](DNF/LearnerBounds.lean#L80)
   in the first conjunct of `Certified.trade` includes
   $k\lceil\log_2(2k)\rceil$ for $k=2^{36D}u$.
   The second conjunct bounds `q` with exponent $bu$ alone.
   [`Run.trade_eq`](DNF/RunLearners.lean#L122), [`Verified.trade`](DNF/Verified.lean#L103)
   and `Uniform.paper .trade` preserve this distinction. Compare
   [time growth](DNF/UniformExponents.lean#L30) with [queries](DNF/UniformPaper.lean#L19);
   `level` allows two extra bits for rounding.

### Lemma 10.1: Matching parities

**p. 35** · `lem:match` · `parities.tex:5`

Start with [`Access.match_parities`](DNF/Standalone.lean#L16). The dictionary
[`Parity.short`](DNF/Matching.lean#L30) consists of all characters with
support size at most $t$. For a fixed bounded input, the chance **any**
correlation error exceeds $\eta$ is at most $\eta$.

[`Parity.finds`](DNF/Matching.lean#L55) uses 7.1 on the half-residual.
[`Parity.match_parities`](DNF/Matching.lean#L75) applies the update argument,
and [`Parity.uniform_sites`](DNF/Matching.lean#L79) checks the marginals.
Lean chooses `u = max (lg t) (bits (1/η))` so $2^{-u}\le\eta$ even when
$t$ is large. The list length bound uses `over n`, a ceiling log of
[`Cost.dim`](DNF/Counts.lean#L13); exponentiating it costs only a polynomial
in $\log(2+n)$. This procedure outputs a bounded score. For a single proper
parity hypothesis see [7.2](#corollary-72-proper-parity-learning).

### Lemma 10.2: Weighted Fourier sum

**pp. 35–36** · `lem:weighted` · `parities.tex:17`

Start with [`weighted_circuit`](DNF/Learning.lean#L55).
[`Spectrum.norm`](DNF/Norm.lean#L13) sums $4^{|S|}|\widehat f(S)|$.
In this formula $|S|$ counts the ones in the frequency word. With `d = h−2`,
`beta m (d+1)` gives the paper's $b$ and [`Threshold.K`](DNF/Threshold.lean#L77)
is $60\cdot2^{h-1}$. The expectation is over the restriction of `bit f`.

The key difference from 8.4 is the cost of a branch after future
restrictions. See [`Spectrum.literal_expected`](DNF/Norm.lean#L94)
and [`Spectrum.branch`](DNF/Norm.lean#L119). The last round costs at most
60 by [`Spectrum.last`](DNF/Weighted.lean#L27). For each prior round
[`Switch.path_cost`](DNF/Moments.lean#L80) bounds the expected
$(1+4q)^J$ by 2. [`Spectrum.weighted`](DNF/Weighted.lean#L76) combines them.
For the separate observation about degree just before the lemma, see
[`Spectrum.degree_bounds`](DNF/Degree.lean#L105): degree at most $a$
gives the bounds $2^a$ and $8^a$ for a bounded integer-valued function.

### Theorem 10.3: Thresholds using parities

**p. 36, (35)** · `thm:threshold` · `parities.tex:46`

Start with [`Certified.threshold`](DNF/Certified.lean#L56). Use the same
`MarginCircuit` promise as in 9.1 and `d = h−2`. There is no public width
choice here: `D = 0` in `Uniform.paper .threshold`.

1. [`Spectrum.truncate`](DNF/Weighted.lean#L83) moves high frequencies into
   the error. [`Threshold.parity_repr`](DNF/Threshold.lean#L82) gives
   $A=K_h W$ and $E=K_h W/4^t$ on a line.
2. Lean uses the [full precision](DNF/Threshold.lean#L100)
   $t=\lceil\log_2(128bK_hW/\varepsilon)\rceil$ as its degree cutoff.
   The paper uses half the bit count rounded up. The padded
   [`Threshold.parity_grid`](DNF/Threshold.lean#L106) gives
   $6bK_hW/2^t\le\varepsilon/16$.
   [`Threshold.threshold`](DNF/Threshold.lean#L133) applies the margin bound.
3. [`Cost.threshold_scale`](DNF/ThresholdScale.lean#L12) bounds $b$ above
   and below by depth-dependent multiples of $L^{h-1}$ and bounds the
   exponent by `2*b*bits (2*b*W/ε)`. Compare
   [`Run.threshold_eq`](DNF/RunLearners.lean#L136),
   [`Verified.threshold`](DNF/Verified.lean#L111) and the
   [uniform exponent after rounding](DNF/UniformExponents.lean#L32).

### Lemma 11.1: Explicit clauses

**pp. 37–38** · `lem:sparse` · `sparse.tex:7`

Start with [`Sparse.sparse`](DNF/Sparse.lean#L223). For $D\ge1$ and
$u\ge1024D^2$, the input is a width-$D$ CNF and `L i` are at most $2^u$
explicit lists of clauses, still of width at most $D$.
[`Sparse.length`](DNF/Sparse.lean#L15) sums literal occurrences. Compare
the bound $128D^3((16D)^8)^{D-1}u$ directly, then read disjointness,
pointwise domination and the $2^{-u}$ loss in the last three conjuncts.

* [`Sparse.measure`](DNF/Avoidance.lean#L224) bounds acceptance in terms of
  weighted clause counts. [`Sparse.find`](DNF/Petals.lean#L47) identifies a
  core for branching. [`Sparse.build`](DNF/Sparse.lean#L157) tracks the
  increase in weight and the size of the forced pattern. For the final count
  Lean reuses the [cover argument](DNF/Disjoint.lean#L59) from 6.3; the
  paper counts padded paths.
* **Optional learner after the lemma.** [`Sparse.substitution`](DNF/SparseWidth.lean#L76)
  and [`Sparse.reconstruction`](DNF/SparseWidth.lean#L93) put these clauses
  into 8.1. [`Sparse.trade`](DNF/SparseLearner.lean#L16) raises $u$ to at
  least $1024D^2$. [`Sparse.parameters`](DNF/SparseLearner.lean#L56)
  checks the top-gate choice for $L\ge2$. See [`Run.sparse_eq`](DNF/RunLearners.lean#L128),
  [`Verified.sparse`](DNF/Verified.lean#L120) and `Uniform.paper .sparse`
  with the same public `d`, `D`, `W` conditions as 9.1.

## Appendices

### Proposition A.1: Grid size

**pp. 40–41, (36)–(38)** · `prop:grid-size` · `grid-size.tex:9`

Start with [`Obstruction.large_grid`](DNF/GridWitness.lean#L91).
Read `a` as $\alpha$. After choosing $\alpha,c>0$, Lean supplies a positive
exponent constant and a cutoff. For each sufficiently large $n$ it chooses
**one DNF before the grid parameters**. The DNF has at most $n$ terms and
is monotone and read-once. Put $\varepsilon=n^{-\alpha}$ and
$k\le(\log_2 n)^c$. The final event says the grid has **too few** distinct points:
fewer than $n^{C\log_2 n/\log_2\log_2 n}$.

1. **Check the scope first.** [`Obstruction.LineTest`](DNF/GridWitness.lean#L13)
   allows an arbitrary parity times a bounded function of at most $k$ bits.
   [`Obstruction.GridBudget`](DNF/GridWitness.lean#L17) imposes (36) and a
   representation for a chosen direction `j`. The paper supplies one for
   every direction. [`Obstruction.MatchesLines`](DNF/GridSize.lean#L21)
   requires matching in each block for a dictionary containing 1.
   This lower bound concerns grids satisfying these hypotheses.
2. **Check precision.** [`Obstruction.parameters`](DNF/GridScale.lean#L62)
   uses $m=2^{8t}$ terms per group of width $8t+2$, a different constant
   choice from the paper. [`Obstruction.expected`](DNF/Precision.lean#L35)
   gives the $2(1/32)^t$ bound of (38). Compare it with the test bound
   [`Obstruction.blind`](DNF/Blind.lean#L146).
   [`Obstruction.Budget.bound`](DNF/Precision.lean#L104) and
   [`Obstruction.room`](DNF/Precision.lean#L88) express the constraint
   behind (37) via an integer number of bits, `cells`. In particular,
   $4\eta\,2^{\mathrm{cells}}\le1$ forces $\log_2(1/\eta)\ge\mathrm{cells}+2$.
3. **Check distinctness and probability.** [`Obstruction.full`](DNF/Cells.lean#L99)
   takes a product of **sets** of visited points. [`Obstruction.enough_points`](DNF/Cells.lean#L113)
   and [block occupancy](DNF/Occupancy.lean#L91) combine in
   [`Obstruction.grid_size`](DNF/GridSize.lean#L41). The failure bound
   $2n^{-\alpha}+2(\log_2 n)^2/n$ [tends to zero](DNF/GridScale.lean#L52),
   which explains the opening `Tendsto` in `large_grid`.

### Proposition B.1: Global Fourier approximation

**pp. 42–43** · `prop:global-fourier` · `optimality/fourier-lower-bound.tex:13`

Start with [`Tribes.hard_dnf`](DNF/Coordinates.lean#L119) and open
[`Tribes.Hard`](DNF/Coordinates.lean#L110). Fix $a>0$. For each sufficiently
large $n$ and each $n^{-a}\le\varepsilon\le1/8$, the DNF can depend on
$\varepsilon$ and must work for **every real approximant** `g`.
[`Tribes.ReadOnce`](DNF/Coordinates.lean#L115) gives at most $n$ terms
with pairwise disjoint sets of variables and only positive literals.
The hypothesis is `l1 (signed f-g) ≤ 2*ε`. Writing
$S=n^{\log_2(1/\varepsilon)/64}$, the conclusions are
[`Walsh.mass`](DNF/Fourier.lean#L75) at least $2S$ and
[`Walsh.supp`](DNF/LowerBound.lean#L56) of cardinality at least $S$.
Here `mass` means the **sum of absolute coefficients**. Squared coefficients
appear separately in the concentration statement.

**Proof route.** Compare the [group formulas for the DNF and labels](DNF/Tribes.lean#L17)
with the paper's $C,Y$. [`Tribes.labels_hat`](DNF/Tribes.lean#L128) and
[`Tribes.labels_corr`](DNF/Tribes.lean#L146) give the small coefficients
and large correlation. [`Tribes.parameters`](DNF/LowerBound.lean#L118)
chooses the width using powers of 16 and verifies that the groups fit in
$n$ bits. [`Walsh.support_lower`](DNF/LowerBound.lean#L66) converts those
estimates into the two lower bounds. [`Tribes.global_fourier`](DNF/LowerBound.lean#L188)
uses grouped coordinates; [`Tribes.flat_spectrum`](DNF/Coordinates.lean#L38)
transfers the spectrum to the ordinary cube.

**To check all consequences for the same example**, begin with
[`Tribes.witnesses`](DNF/AppendixB.lean#L30). Its
[`Tribes.Witness`](DNF/AppendixB.lean#L16) packages the formula, labels,
correlation, coefficient cap and sparse threshold score.

| Paper paragraph | Lean check |
| --- | --- |
| Fourier concentration | [`Tribes.Witness.concentration`](DNF/AppendixB.lean#L78) says squared tail at most $\zeta\le4\varepsilon^2$ forces at least $(2S)^2$ retained frequencies. |
| Agnostic regression | [`Tribes.Witness.regression`](DNF/AppendixB.lean#L69) accepts either approximation of the sign or absolute loss against $Y$ within $2\varepsilon$ of the comparator. Both give the same mass and support bounds. |
| Access only to large coefficients | [`Tribes.Witness.shift_once`](DNF/AppendixB.lean#L89) and [`Tribes.Witness.shift_size`](DNF/AppendixB.lean#L103) preserve the read-once size bound under translation. Above the cap, [`Tribes.Witness.empty_report`](DNF/AppendixB.lean#L119) makes every report identical. [`Tribes.Witness.blind`](DNF/AppendixB.lean#L127) bounds success averaged over translations by `cap²/(4ε²)` and [`Tribes.Witness.blind_limit`](DNF/AppendixB.lean#L142) by $n^{-1/64}$. This concerns learners seeing only that report. |
| Classification versus approximation | The `threshold` field and [`Tribes.classification`](DNF/Consequences.lean#L79) give an exact sign using a score with at most $1+n^2$ frequencies. The lower bound is on approximating the sign itself in average absolute error. |
| Consequence for 1.1, p. 6 | [`Tribes.learned_support`](DNF/Coordinates.lean#L135) bounds by $\delta$ the probability that the agnostic algorithm's returned sign has support smaller than $S$ on the constructed deterministic instance. |

### The general DNF bound from small bias

**p. 43** · Final paragraph of Appendix B · `optimality/fourier-lower-bound.tex:119`

Start with [`DETT.hard_dnf`](DNF/DETT.lean#L227). It uses the construction
in the proof of De et al. (2010, Theorem 5.9). Let $C_0$ be the sign of
the resulting DNF on $n$ bits with at most $n$ terms. In the same parameter
range as B.1, every real $P$ with $\mathbb E_U|C_0-P|\le2\varepsilon$
has spectral norm at least $n^{\log_2(1/\varepsilon)/64}$.
For the monotone read-once DNF and the agnostic conclusions, use
[Proposition B.1](#proposition-b1-global-fourier-approximation).

1. **Find the DNF.** In [`DETT.formula`](DNF/DETT.lean#L61), `e` places
   $r\ell$ active bits and $d$ unused bits on the ordinary cube. The DNF
   accepts if any block has weight nonzero modulo three.
   [`DETT.dnf`](DNF/DETT.lean#L65) lists one term per accepting assignment
   of each block, at most $r2^\ell$ in all. These terms can share variables
   and use negations.
2. **Check the change of distribution.** Let $U$ be uniform and condition
   on the *total* active weight being nonzero modulo three to obtain $D$.
   [`DETT.center`](DNF/ModThree.lean#L122) writes $Z=D/U-1$ directly:
   `hit 0` indicates weight divisible by three, and `prob m 0` is its
   uniform mean for $m=r\ell$ bits. The conditioning event has
   [probability at least half](DNF/ModThree.lean#L49). Hence
   [`DETT.center_bounded`](DNF/ModThree.lean#L124) gives $|Z|\le1$, and
   [`DETT.center_mean`](DNF/ModThree.lean#L135) gives $\mathbb E_U Z=0$.
   The pointwise bound is what lets a uniform error estimate control
   $|\langle C_0-P,Z\rangle|$. Small bias alone would not give this step.
3. **Compare the correlations.** Rejection forces every block weight to
   be divisible by three, so $Z=-1$ there. By
   [independence](DNF/DETT.lean#L93) and the
   [one-block probability bound](DNF/ModThree.lean#L57),
   [`DETT.correlation`](DNF/DETT.lean#L107) gives
   $\langle C_0,Z\rangle=2\Pr_U[C_0=-1]\ge2\cdot4^{-r}$.
   This covers $r=1,2$ as well. For parities,
   [`DETT.small_bias`](DNF/ModThree.lean#L143) gives an explicit version
   of De et al.'s Lemma 5.8: $|\widehat Z(S)|\le2(7/8)^{r\ell}$. The proof
   [tracks three residues](DNF/ModThree.lean#L66): their centered coefficients
   sum to zero, and each bit [shrinks a quadratic form](DNF/ModThree.lean#L96)
   by a factor of at most $3/4$. [`DETT.active_hat`](DNF/DETT.lean#L29)
   gives zero for any parity involving an unused bit.
4. **Finish the bound.** In [`DETT.approximation`](DNF/DETT.lean#L125),
   $2\varepsilon\le4^{-r}$ gives $\langle C_0,Z\rangle\ge4\varepsilon$.
   The approximation loses at most $2\varepsilon$ of this correlation.
   [`Walsh.corr_mass`](DNF/Fourier.lean#L121) uses
   [Parseval's identity](DNF/Fourier.lean#L105) to give
   $2\varepsilon\le\langle P,Z\rangle\le 2(7/8)^{r\ell}\sum_S|\widehat P(S)|$.
   [`DETT.parameters`](DNF/DETT.lean#L172) implements the floors by
   $4^\ell\le n<4^{\ell+1}$ and $4^{-(r+1)}<2\varepsilon\le4^{-r}$.
   It checks the term budget and the [final exponent](DNF/DETT.lean#L153)
   for sufficiently large $n$ throughout
   $n^{-a}\le\varepsilon\le1/8$.

[Return to the result index](#find-a-result) · [Project README](README.md) ·
[Full axiom audit](Audit.lean)
