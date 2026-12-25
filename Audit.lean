import DNF
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean` after building the library.
Each paper label has a primary declaration. The final check includes
all auxiliary and private proofs in every imported DNF module. -/

#print axioms DNF.Certified.dnf                     -- thm:dnf
#print axioms DNF.Certified.width
#print axioms DNF.Certified.main                    -- thm:main
#print axioms DNF.Certified.agnostic_ac             -- thm:agnostic-ac
#print axioms DNF.Cartesian.grid                    -- prop:grid
#print axioms DNF.Cartesian.convex_grid
#print axioms DNF.Potential.ofConvex
#print axioms DNF.Cartesian.safe
#print axioms DNF.Cartesian.queries
#print axioms DNF.Cartesian.nonadaptive
#print axioms DNF.Cartesian.uniform_address
#print axioms DNF.Cartesian.calculation_count
#print axioms DNF.Quadratic.criterion               -- prop:criterion
#print axioms DNF.Quadratic.derivative
#print axioms DNF.Quadratic.convex
#print axioms DNF.agnostic_validation
#print axioms DNF.margin                            -- cor:margin
#print axioms DNF.margin_expected
#print axioms DNF.Reverse.reverse_expansion         -- lem:reverse
#print axioms DNF.Pattern.first_hit                 -- lem:firsthit
#print axioms DNF.Naming.describe_first             -- lem:describe
#print axioms DNF.Naming.describe
#print axioms DNF.Naming.FirstUse.encoded
#print axioms DNF.Description.disjoint_descriptions
#print axioms DNF.Access.bucket                     -- lem:bucket
#print axioms DNF.Access.records
#print axioms DNF.Bucket.find_short
#print axioms DNF.Cost.parity_work                  -- cor:agnostic-parities
#print axioms DNF.Access.local_tests                -- lem:local
#print axioms DNF.Naming.match_first
#print axioms DNF.Naming.all_tests
#print axioms DNF.Line.Calibrated.interval
#print axioms DNF.Access.reconstruction             -- lem:reduce
#print axioms DNF.Reduction.reconstruction
#print axioms DNF.OnLines.compose
#print axioms DNF.Reduction.random_reconstruction
#print axioms DNF.Reduction.convex
#print axioms DNF.Switch.mixed                      -- lem:switch
#print axioms DNF.Switch.common_tree
#print axioms DNF.Circuit.one                       -- lem:one
#print axioms DNF.Circuit.surviving
#print axioms DNF.many_circuit                      -- lem:many
#print axioms DNF.Circuit.signed_terms
#print axioms DNF.Certified.trade                   -- thm:trade
#print axioms DNF.Access.match_parities             -- lem:match
#print axioms DNF.Parity.match_parities
#print axioms DNF.weighted_circuit                  -- lem:weighted
#print axioms DNF.Certified.threshold               -- thm:threshold
#print axioms DNF.Cost.threshold_scale
#print axioms DNF.Sparse.sparse                     -- lem:sparse
#print axioms DNF.Sparse.reconstruction
#print axioms DNF.Sparse.trade
#print axioms DNF.Sparse.parameters
#print axioms DNF.Obstruction.large_grid            -- prop:grid-size
#print axioms DNF.Obstruction.grid_size
#print axioms DNF.Tribes.witnesses                  -- prop:global-fourier
#print axioms DNF.Tribes.Witness.regression
#print axioms DNF.Tribes.Witness.hard
#print axioms DNF.Tribes.Witness.concentration
#print axioms DNF.Tribes.Witness.shift_once
#print axioms DNF.Tribes.Witness.shift_size
#print axioms DNF.Tribes.Witness.empty_report
#print axioms DNF.Tribes.Witness.blind
#print axioms DNF.Tribes.Witness.blind_limit
#print axioms DNF.Tribes.hard_dnf
#print axioms DNF.Tribes.global_fourier
#print axioms DNF.Tribes.hidden_labels
#print axioms DNF.Tribes.learned_support

-- Appendix B, final paragraph: general DNFs via De et al., Theorem 5.9
#print axioms DNF.DETT.center_bounded
#print axioms DNF.DETT.small_bias
#print axioms DNF.DETT.dnf
#print axioms DNF.DETT.correlation
#print axioms DNF.DETT.approximation
#print axioms DNF.DETT.hard_dnf

-- Supporting facts and comparisons
#print axioms DNF.Decision.dnf
#print axioms DNF.Decision.mass
#print axioms DNF.Decision.pair_lower
#print axioms DNF.Intro.uniform_sample
#print axioms DNF.Intro.width_elimination
#print axioms DNF.Intro.jackson
#print axioms DNF.Intro.weak_learner
#print axioms DNF.Walsh.entropy_tail
#print axioms DNF.Walsh.moment_tail
#print axioms DNF.Spectrum.degree_bounds
#print axioms DNF.Circuit.computes_iff
#print axioms DNF.Circuit.SignedDAG.push
#print axioms DNF.Circuit.layered
#print axioms DNF.Circuit.reduce_width

-- Exact probabilities and computational bounds
#print axioms DNF.disagreement
#print axioms DNF.Access.implement
#print axioms DNF.Arithmetic.Realizes.protocol
#print axioms DNF.Arithmetic.Realizes.bounded
#print axioms DNF.Arithmetic.local_program
#print axioms DNF.Arithmetic.parity_program
#print axioms DNF.Arithmetic.bucket_program
#print axioms DNF.Parity.verified
#print axioms DNF.Oracle.transcript
#print axioms DNF.Oracle.dyadic
#print axioms DNF.Oracle.bits_per_round
#print axioms DNF.Boolean.compile
#print axioms DNF.Boolean.netlist
#print axioms DNF.deliver_correct
#print axioms DNF.Device.predicts
#print axioms DNF.Device.passes
#print axioms DNF.Stored.Program.correct
#print axioms DNF.Stored.Image.prepares
#print axioms DNF.Stored.Image.predicts
#print axioms DNF.Stored.Image.train_eq
#print axioms DNF.Cost.RunsWithin.stored
#print axioms DNF.Dynamic.agnostic
#print axioms DNF.Dynamic.trade
#print axioms DNF.Dynamic.threshold
#print axioms DNF.Dynamic.main
#print axioms DNF.Parity.device
#print axioms DNF.Dynamic.full_eq
#print axioms DNF.Cost.devices
#print axioms DNF.Cost.polynomial_size
#print axioms DNF.Cost.inverse_polylog
#print axioms DNF.Cost.inverse_polynomial

-- Executable public parameter and truth table calculations
#print axioms DNF.Naming.Table.correct
#print axioms DNF.Naming.Table.generated
#print axioms DNF.Naming.Table.local_sizes
#print axioms DNF.Naming.Table.library_size
#print axioms DNF.Schedule.local_candidates
#print axioms DNF.Schedule.local_length
#print axioms DNF.Schedule.parity_length
#print axioms DNF.Schedule.agnostic_eq
#print axioms DNF.Schedule.trade_eq
#print axioms DNF.Schedule.fast_eq
#print axioms DNF.Schedule.realizable_eq
#print axioms DNF.Schedule.proper_eq
#print axioms DNF.Schedule.capacity_eq

-- Executable learners, with rational public parameters and fair bits
#print axioms DNF.Run.minimum_eq
#print axioms DNF.Run.list_eq
#print axioms DNF.Run.parity_eq
#print axioms DNF.Run.localLine_eq
#print axioms DNF.Run.grid_correct
#print axioms DNF.Run.Procedure.history_eq
#print axioms DNF.Run.assemble_eq
#print axioms DNF.Run.dnf_eq
#print axioms DNF.Run.width_eq
#print axioms DNF.Run.agnosticAC_eq
#print axioms DNF.Run.realizable_eq
#print axioms DNF.Run.trade_eq
#print axioms DNF.Run.threshold_eq
#print axioms DNF.Run.sparse_eq
#print axioms DNF.Run.proper_eq

-- Fair-bit counts, instrumented evaluation, and the risk of the executable learners
#print axioms DNF.Run.Engine.bits
#print axioms DNF.Run.Finder.measured_eq
#print axioms DNF.Run.Finder.measured_le
#print axioms DNF.Run.LineMeter.compute_le
#print axioms DNF.Run.LineMeter.history_le
#print axioms DNF.Run.Meter.train_le
#print axioms DNF.Run.Program.meter
#print axioms DNF.Run.Program.measured_bound
#print axioms DNF.Run.Program.agnostic_bound
#print axioms DNF.Run.Program.trade_bound
#print axioms DNF.Run.Program.threshold_bound
#print axioms DNF.Run.Program.sparse_bound
#print axioms DNF.Run.Program.realizable_bound
#print axioms DNF.Run.Program.proper_bound

-- Executable generation of the final deterministic predictor
#print axioms DNF.Emit.Code.run_ok
#print axioms DNF.Emit.Mesh.move
#print axioms DNF.Emit.integral
#print axioms DNF.Emit.average_fit
#print axioms DNF.Emit.table_small
#print axioms DNF.Emit.history_fit
#print axioms DNF.Emit.input_ready
#print axioms DNF.Emit.Shared.checked
#print axioms DNF.Emit.circuit
#print axioms DNF.Emit.Code.netlist
#print axioms DNF.Emit.parities_ok
#print axioms DNF.Emit.descriptions_ok
#print axioms DNF.Emit.loop_ok
#print axioms DNF.Emit.engine_ok
#print axioms DNF.Emit.grid_ok
#print axioms DNF.Emit.history_ok
#print axioms DNF.Emit.train_ok
#print axioms DNF.Emit.Pool.make_ok
#print axioms DNF.Emit.Pool.measured
#print axioms DNF.Emit.Pool.score_fit
#print axioms DNF.Emit.Pool.cap_size
#print axioms DNF.Emit.Pool.unit_cost
#print axioms DNF.Emit.Pool.within
#print axioms DNF.Run.Program.delivery
#print axioms DNF.Verified.Access.emitted
#print axioms DNF.Verified.Access.predictor
#print axioms DNF.Verified.Access.output
#print axioms DNF.Verified.Competitive.output
#print axioms DNF.Verified.Learns.output
#print axioms DNF.Verified.Access.measured
#print axioms DNF.Verified.Access.stored
#print axioms DNF.Verified.dnf
#print axioms DNF.Verified.width
#print axioms DNF.Verified.agnostic_ac
#print axioms DNF.Verified.main
#print axioms DNF.Verified.trade
#print axioms DNF.Verified.threshold
#print axioms DNF.Verified.sparse
#print axioms DNF.Verified.parity

-- Constructive compilation and validation of Boolean predictors
#print axioms DNF.Hardware.Chip.run_plus
#print axioms DNF.Hardware.Chip.run_minus
#print axioms DNF.Hardware.Chip.run_multiply
#print axioms DNF.Hardware.Chip.run_divide
#print axioms DNF.Hardware.Chip.run_euclid
#print axioms DNF.Hardware.Chip.run_normalize
#print axioms DNF.Hardware.Chip.run_operation
#print axioms DNF.Hardware.Chip.size_operation
#print axioms DNF.Hardware.compile_correct
#print axioms DNF.Hardware.predictor_size
#print axioms DNF.Hardware.link_ok
#print axioms DNF.Hardware.counted_ok
#print axioms DNF.Hardware.construction_bound
#print axioms DNF.Hardware.build_ok
#print axioms DNF.Hardware.tally_ok
#print axioms DNF.Hardware.selectIndex_ok
#print axioms DNF.Hardware.work_le
#print axioms DNF.Hardware.best_ok
#print axioms DNF.Hardware.train_ok
#print axioms DNF.Hardware.visits_ok
#print axioms DNF.Hardware.total
#print axioms DNF.Schedule.limit_eq
#print axioms DNF.Schedule.properLimit_eq
#print axioms DNF.Verified.Access.hardware
#print axioms DNF.Verified.Access.combined
#print axioms DNF.Verified.Access.binary
#print axioms DNF.Verified.Competitive.binary
#print axioms DNF.Verified.Learns.binary
#print axioms DNF.Verified.binary_parity

-- Uniform bit and pointer programs, including public preprocessing
#print axioms DNF.Uniform.Fast.loop
#print axioms DNF.Uniform.Fast.exec
#print axioms DNF.Uniform.image_ok
#print axioms DNF.Uniform.image_bits
#print axioms DNF.Uniform.Count.divider
#print axioms DNF.Uniform.Count.gcdGen
#print axioms DNF.Uniform.Ratio.ceil
#print axioms DNF.Uniform.Idx.sample
#print axioms DNF.Uniform.Library.menu
#print axioms DNF.Uniform.Library.book
#print axioms DNF.Uniform.BucketData.testSites
#print axioms DNF.Uniform.BucketData.tests
#print axioms DNF.Uniform.Layout.loop
#print axioms DNF.Uniform.Layers.compute
#print axioms DNF.Uniform.GridData.locate
#print axioms DNF.Uniform.GridData.grid
#print axioms DNF.Uniform.Chain.correct
#print axioms DNF.Uniform.GridData.rounded
#print axioms DNF.Uniform.PoolData.winner
#print axioms DNF.Uniform.Batch.train
#print axioms DNF.Uniform.Trains.cases
#print axioms DNF.Uniform.one
#print axioms DNF.Uniform.several
#print axioms DNF.Uniform.properBatch
#print axioms DNF.Uniform.parity
#print axioms DNF.Uniform.agnostic
#print axioms DNF.Uniform.trade
#print axioms DNF.Uniform.sparse
#print axioms DNF.Uniform.threshold
#print axioms DNF.Uniform.realizable
#print axioms DNF.Uniform.Machine.Implements.queryBit
#print axioms DNF.Uniform.Machine.Implements.outputBits
#print axioms DNF.Uniform.Machine.Implements.gates
#print axioms DNF.Uniform.Machine.Implements.total_le
#print axioms DNF.Uniform.Machine.Implements.law
#print axioms DNF.Uniform.Trains.uniform
#print axioms DNF.Uniform.Public.training
#print axioms DNF.Uniform.Public.Valid.queries
#print axioms DNF.Uniform.Public.Valid.spec
#print axioms DNF.Uniform.Public.input_volume
#print axioms DNF.Uniform.Public.Valid.guarantee
#print axioms DNF.Uniform.Public.allInputs
#print axioms DNF.Uniform.Public.endToEnd
#print axioms DNF.Uniform.Request.Valid.growth
#print axioms DNF.Uniform.Request.Valid.time
#print axioms DNF.Uniform.Request.Valid.calls
#print axioms DNF.Uniform.paper

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DNF).isPrefixOf mod then
      modules := modules + 1
      -- Start at every theorem and follow all dependencies, including
      -- definitions. Unused code generation artifacts aren't proof roots.
      for name in data.constNames do
        if env.find? name matches some (.thmInfo _) then
          names := names.push name
  if names.isEmpty then throwError "No DNF declarations found"
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected dependency: {ax}"
  logInfo m!"Checked {names.size} theorem declarations from {modules} modules. Axioms: {state.axioms}"
