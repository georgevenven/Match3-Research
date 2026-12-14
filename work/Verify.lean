import WindowGap
import GlobalMatch
import CubeGap
import PrefixTheorem
import SumsetTheorem
import MomentExamples
import DigitTheorem
import CertifiedBatch
import AnchoredGap
import RandomBatch
import RandomBudget
import CountGap
import AlphabetTransfer
import ResidueBarrier
import QuadraticBridge
import Deterministic
import FiveGap
import BlockBudget
import IntervalLower
import HashAdaptive
import UniversalList
import BothGap
import DistinctMatch
import DepthGap
import KernelRank
import BoundaryTransformer
/-!
Run `lake build`, then `lake env lean Verify.lean`. Axiom reports should list
only propext, Classical.choice, Quot.sound or a subset of them.
-/

#check Certificate.subpower
#check Certificate.two_layers
#check Transformer.match3
#check BoundaryTransformer.match3
#check BoundaryTransformer.count_error
#print axioms BoundaryTransformer.match3
#print axioms BoundaryTransformer.count_error
#print axioms RealHead.keep_eq
#print axioms BoundaryLayer.read_bank
#check Separation.near_linear
#check Separation.upper
#check OneLayer.lower
#check Separation.one_layer_fails
#print axioms Certificate.subpower
#print axioms Certificate.two_layers
#print axioms Transformer.match3
#print axioms Separation.near_linear
#print axioms Separation.upper
#print axioms OneLayer.lower
#print axioms Separation.one_layer_fails
#print axioms Growth.subpower
#print axioms MatrixHeads.bank_out
#print axioms SparseLayer.layer_route
#print axioms Transformer.apply_eq
#print axioms Transformer.count_error
#print axioms WireCount.param_count_le
#print axioms HeadWords.output
#print axioms Transcript.bound
#print axioms Encoding.correct
#check Network.all_moduli
#check FixedMatch.count_error
#print axioms Network.match3
#print axioms Network.all_moduli
#print axioms Network.keep_eq
#print axioms Network.logits_eq
#print axioms FixedMatch.count_error
#print axioms FullHead.masked
#print axioms FixedScores.dot
#print axioms Packed.decision
#print axioms PhaseKernel.kernel_error
#print axioms PhaseKernel.weight_budget
#print axioms Match3.exact_count
#print axioms ExpGrid.bound
#print axioms Overlap.exists_target_zmod_eq_zero_iff
#print axioms RangeBudget.qc_weight_budget
#print axioms RangeBudget.approxMoment_partial_sum_bound
#print axioms RangeBudget.approxMoment_scaled_numerator_lt

#check DepthGap.separation
#check OrderCertificate.certified
#check ExactMatch3.linear
#check KLower.linear
#check Spectral.transfer
#check FourierLayer.matrix
#check KernelRank.lower
#print axioms DepthGap.separation
#print axioms ExactMatch3.linear
#print axioms KLower.linear
#print axioms KLower.correct
#print axioms AllEncoding.correct
#print axioms RealLower.lower
#print axioms RealLower.grid
#print axioms RatioProtocol.simulate
#print axioms GT.lower
#print axioms OrderCertificate.certified
#print axioms OrderCertificate.subpower
#print axioms MatchK.two_layers
#print axioms MatchK.registers
#print axioms RoundedPower.stable
#print axioms KIdentity.exact_count
#print axioms FourierLayer.matrix
#print axioms Spectral.transfer
#print axioms KernelRank.lower
#check DistinctMatch.two_layers
#check DistinctMatch.interfaces
#print axioms DistinctMatch.two_layers
#print axioms DistinctMatch.count_error
#print axioms DistinctMatch.interfaces
#print axioms DistinctLayer.middle_eq
#print axioms DistinctLayer.read_eq
#print axioms Newton.identity
#print axioms Newton.exclude
#print axioms NewtonError.stable
#print axioms DistinctIdentity.exclusion

#check BothGap.separation
#check FiniteGroups.Good
#print FiniteGroups.Good
#check FiniteGroups.abelian
#check FiniteGroups.cyclic
#check FiniteGroups.xor
#check SharedNetwork.network_eq
#check DistinctLower.linear
#print axioms BothGap.separation
#print axioms BothGap.impossible
#print axioms DistinctLower.linear
#print axioms DistinctLower.correct
#print axioms FiniteGroups.abelian
#print axioms FiniteGroups.two_layers
#print axioms FiniteGroups.cyclic
#print axioms FiniteGroups.xor
#print axioms CharacterChart.abelian
#print axioms CharacterChart.Chart.score
#print axioms CharacterChart.Chart.reverse
#print axioms ShortBasis.exists_basis
#print axioms CharacterRoot.represent
#print axioms Walsh.system
#print axioms Walsh.phase
#print axioms CyclicChart.chart
#print axioms SharedWidth.bound
#print axioms SharedCertificate.budget
#print axioms SharedCertificate.alphabet
#print axioms SharedCertificate.second_small
#print axioms SharedMatrix.score_bank
#print axioms SharedMatrix.read_eq
#print axioms SharedMatrix.copy_pos
#print axioms SharedMatrix.copy_tok
#print axioms SharedNetwork.second_eq
#print axioms SharedNetwork.network_eq
#print axioms SharedCorrect.distinct
#print axioms SharedCorrect.recover
#print axioms SharedRepeat.repeat_count
#print axioms SharedPhase.grid_error
#print axioms SharedBank.analyze
#print axioms Blend.row_error
#print axioms Blend.value_bound
#print axioms GenericHead.error

#check IntervalLower.linear
#print axioms Anchored.reduction
#print axioms IntervalTags.sound
#print axioms IntervalTags.complete
#print axioms IntervalLower.lower
#print axioms IntervalLower.linear

#check HashReduction.probability
#check HashReduction.cubic
#check FixedSeeds.obstruction
#check HashAdaptive.lower
#check UniversalList.exists_list
#print axioms DyadicShift.exists_mul
#print axioms DyadicShift.unit
#print axioms DyadicSplit.split
#print axioms Carry.test_iff
#print axioms Carry.survives
#print axioms Carry.window
#print axioms CarryExceptional.short
#print axioms CarryExceptional.avoid
#print axioms OrbitPacking.count
#print axioms HashCollision.bound
#print axioms WitnessPairs.twice
#print axioms WitnessPairs.twice_strict
#print axioms RepeatBound.probability
#print axioms HashReduction.usual
#print axioms HashReduction.distinct
#print axioms HashReduction.no_false_negative
#print axioms HashReduction.per_output
#print axioms HashReduction.probability
#print axioms HashReduction.cubic
#print axioms FixedSeeds.obstruction
#print axioms HashSupport.witness
#print axioms HashAdversary.indistinguishable
#print axioms HashAdaptive.translated
#print axioms HashAdaptive.lower
#print axioms UniversalList.exists_list

#check SparseAlgorithm.cubic
#check SparseAlgorithm.quartic
#check BlockBudget.budget
#print axioms TickCount.recover
#print axioms ExactGather.dot
#print axioms ExactGather.size_eq
#print axioms ExactGather.gather_eq
#print axioms GatherMatrix.realize
#print axioms GatherMatrix.dimension
#print axioms IntegerHistogram.exact_card
#print axioms SparseRank.rows_eq
#print axioms BlockShape.bounds
#print axioms BlockChain.schedule
#print axioms SparseCells.block_hit
#print axioms SparseCheck.correct
#print axioms SparseRoute.finish_eq
#print axioms SparseAlgorithm.fourthPass_eq
#print axioms SparseAlgorithm.correct
#print axioms SparseAlgorithm.block_bounds
#print axioms SparseAlgorithm.polynomial
#print axioms SparseAlgorithm.cubic
#print axioms SparseAlgorithm.quartic
#print axioms BlockBudget.dimensions
#print axioms BlockBudget.budget
#print axioms BlockBudget.log_bound
#print axioms BlockBudget.sharp

#check FiveMatrix.cubic
#check FiveMatrix.quartic
#check FiveSafe.certified
#check FiveGap.separation
#print axioms FiniteSlots.job_cut
#print axioms FiniteSlots.test_cut
#print axioms MeanMatrix.realize
#print axioms MeanBound.error
#print axioms FixedMean.error
#print axioms MeanOps.realize
#print axioms MeanOps.sum_eq
#print axioms MeanOps.positive_iff
#print axioms MeanRank.descend_eq
#print axioms MeanRank.rows_eq
#print axioms MeanCells.third_eq
#print axioms MeanRoute.fourth_eq
#print axioms MeanFive.finish_eq
#print axioms MeanFive.correct
#print axioms FiveWire.coord
#print axioms FiveRank.run_eq
#print axioms FiveThird.run_eq
#print axioms FiveFourth.run_eq
#print axioms FiveLast.run_eq
#print axioms FiveMatrix.correct
#print axioms FiveMatrix.cubic
#print axioms FiveMatrix.quartic
#print axioms FiveMatrix.dimensions
#print axioms FiveMatrix.resource
#print axioms FiveAlphabet.alphabet
#print axioms GatherWords.query
#print axioms GatherWords.key
#print axioms GatherWords.sum
#print axioms FiveLimits.radix
#print axioms FiveLimits.third
#print axioms FiveLimits.fourth
#print axioms FiveLimits.last
#print axioms FiveSafe.main
#print axioms FiveSafe.cubic
#print axioms FiveSafe.quartic
#print axioms FiveGrowth.gap
#print axioms TripleEquiv.distinct
#print axioms TripleEquiv.ordered
#print axioms FiveGap.lower
#print axioms FiveGap.separation

#check CountOracle.implements
#check Deterministic.transfer
#check Deterministic.quartic
#print axioms CountOracle.wraps
#print axioms CubicTags.test
#print axioms CubicTags.carry
#print axioms TaggedOracle.ask_eq
#print axioms TaggedOracle.probe_eq
#print axioms TaggedOracle.pair
#print axioms TaggedOracle.refine_eq
#print axioms PrimePool.supply
#print axioms PrimePool.few
#print axioms PrimeLoss.shrink
#print axioms PrimeLoss.weak
#print axioms CountGreedy.best
#print axioms CountGreedy.total
#print axioms CountGreedy.step
#print axioms CountGreedy.bound
#print axioms PrimeBudget.room
#print axioms PrimeBudget.final
#print axioms PrimeBridge.clean_prime
#print axioms PrimeBridge.finish_eq
#print axioms PrimeBridge.solve_eq
#print axioms PrimeBridge.transfer_eq
#print axioms PrimeBridge.reduction
#print axioms PrimeGrowth.sandwich
#print axioms PrimeGrowth.subpower
#print axioms PrimeRound.valid
#print axioms PrimeRound.loop_eq
#print axioms PrimeRound.algorithm_eq
#print axioms PrimeRound.count
#print axioms PrimeCalls.bound
#print axioms PrimeCalls.subpower
#print axioms Deterministic.count
#print axioms Deterministic.correct
#print axioms Deterministic.quartic
#print axioms Deterministic.subpower
#print axioms Deterministic.transfer

#check QuadraticBridge.transfer
#check QuadraticBridge.cubic
#check QuadraticBridge.quartic
#print axioms PrimeCertify.refine_le
#print axioms PrimeCertify.iff_exact
#print axioms ActiveRows.masked
#print axioms ActiveRows.initial
#print axioms ActiveRows.bound
#print axioms PrimeTrial.outcome
#print axioms PrimeTrial.active_qty
#print axioms PrimeTrial.charge
#print axioms PrimeTrial.residual
#print axioms QuadraticBudget.room
#print axioms QuadraticBudget.enough
#print axioms QuadraticBudget.gone
#print axioms QuadraticBudget.depth
#print axioms Retry.scalar
#print axioms Retry.progress
#print axioms Retry.solve
#print axioms Retry.correct
#print axioms Quadratic.high
#print axioms Quadratic.ready
#print axioms Quadratic.magnitude
#print axioms Quadratic.correct
#print axioms Quadratic.cubic
#print axioms Quadratic.quartic
#print axioms QuadraticCalls.bound
#print axioms QuadraticCalls.subpower
#print axioms RetryWire.greedy_eq
#print axioms RetryWire.local_le
#print axioms RetryWire.decide_congr
#print axioms RetryWire.once_eq
#print axioms RetryWire.sweep_eq
#print axioms RetryWire.algorithm_eq
#print axioms QuadraticBridge.correct
#print axioms QuadraticBridge.cubic
#print axioms QuadraticBridge.quartic
#print axioms QuadraticBridge.count
#print axioms QuadraticBridge.subpower
#print axioms QuadraticBridge.depth
#print axioms QuadraticBridge.transfer

#check ResidueBarrier.barrier
#check ResidueBarrier.stuck
#print axioms ResidueGrid.many
#print axioms ResidueGrid.cover
#print axioms InjectionCount.lower
#print axioms InjectionCount.zero
#print axioms GridInput.cases'
#print axioms GridInput.good
#print axioms GridInput.anchor
#print axioms GridInput.gap
#print axioms GridInput.sides
#print axioms GridInput.policy_ok
#print axioms GridInput.pair_inj
#print axioms ResidueBarrier.miss
#print axioms ResidueBarrier.contaminate
#print axioms ResidueBarrier.barrier
#print axioms ResidueBarrier.stuck

#check AlphabetTransfer.equivalence
#check AlphabetTransfer.upward
#check LengthBridge.linear
#print axioms TargetShift.iff_target
#print axioms TargetShift.transfer
#print axioms ReplicateCounts.onto
#print axioms ReplicateCounts.sum
#print axioms ReplicateCounts.ordered
#print axioms ReplicateDiagonal.split
#print axioms ReplicateDiagonal.copies
#print axioms GridReplication.replicate
#print axioms GridReplication.scale
#print axioms PosFree.grid_eq
#print axioms PosFree.boundary_eq
#print axioms TileBlocks.projection
#print axioms TileBlocks.score_eq
#print axioms TileBlocks.raw_eq
#print axioms TileBlocks.step_eq
#print axioms TileBlocks.run_eq
#print axioms TileBlocks.output_eq
#print axioms TileBlocks.resources
#print axioms ReplicateLayers.boundary
#print axioms ReplicateLayers.grid
#print axioms ReplicateLayers.coord_eq
#print axioms ReplicateLayers.raw_eq
#print axioms ReplicateLayers.step_eq
#print axioms ReplicateLayers.run_eq
#print axioms ReplicateLayers.output_eq
#print axioms TraceWords.matrix
#print axioms TraceWords.block
#print axioms TraceWords.uses
#print axioms TraceWords.fits
#print axioms TileWords.matrix
#print axioms TileWords.block
#print axioms TileWords.uses
#print axioms TileWords.fits
#print axioms CountRemainder.reduce
#print axioms CountRemainder.le
#print axioms CountRemainder.restore
#print axioms CountRemainder.bit_pos
#print axioms CountRemainder.any
#print axioms LengthBridge.positive
#print axioms LengthBridge.pointwise
#print axioms LengthBridge.correct
#print axioms LengthBridge.stored
#print axioms LengthBridge.resources
#print axioms LengthBridge.dimensions
#print axioms LengthBridge.linear
#print axioms ResizeCost.resize
#print axioms ResizeCost.quartic
#print axioms AlphabetTransfer.resize
#print axioms AlphabetTransfer.shape
#print axioms AlphabetTransfer.upward
#print axioms AlphabetTransfer.specialize
#print axioms AlphabetTransfer.iff_all
#print axioms AlphabetTransfer.linear
#print axioms AlphabetTransfer.power
#print axioms AlphabetTransfer.equivalence

#check CountGap.separation
#check CountSafe.certified
#check CountSafe.cubic
#check CountSafe.quartic
#check CountStage.polynomial
#check CountGap.instantiate
#print axioms CoverBarrier.cover
#print axioms CoverBarrier.lift
#print axioms ValuePairs.zero
#print axioms ValuePairs.counts
#print axioms WeightedReturn.recover
#print axioms Owner.normalize
#print axioms Owner.identifies
#print axioms CellSum.per_slot
#print axioms CellSum.expand
#print axioms CountJob.pay_zero
#print axioms CountJob.owned
#print axioms CountJob.shaped
#print axioms JobTotal.once
#print axioms JobTotal.mass
#print axioms JobTotal.swap
#print axioms JobTotal.total
#print axioms JobTotal.decode
#print axioms JobTotal.bound
#print axioms JobCells.live
#print axioms JobCells.expanded
#print axioms JobCells.routed
#print axioms JobCells.bounded
#print axioms JobCells.cut
#print axioms CountAux.correct
#print axioms CountLast.run_eq
#print axioms CountLast.live
#print axioms CountFourth.main_eq
#print axioms CountFourth.extra_eq
#print axioms CountFourth.main_data
#print axioms CountFourth.run_eq
#print axioms CountStage.parameters
#print axioms CountStage.payload
#print axioms CountStage.deliver
#print axioms CountStage.correct
#print axioms CountStage.polynomial
#print axioms CountStage.quadratic
#print axioms CountStage.cubic
#print axioms CountStage.quartic
#print axioms CountDimensions.dimensions
#print axioms CountDimensions.resource
#print axioms CountLimits.fourth
#print axioms CountLimits.last
#print axioms CountGrowth.gap
#print axioms CountSafe.main
#print axioms CountSafe.polynomial
#print axioms CountSafe.quadratic
#print axioms CountSafe.cubic
#print axioms CountSafe.quartic
#print axioms CountGap.threshold
#print axioms CountGap.separation
#print axioms CountGap.instantiate

#check AnchoredGap.separation
#check RandomQuadratic.transfer
#check RandomBatch.realize
#check RandomBatch.card
#check RandomBudget.schedule
#print axioms AnchoredGap.room
#print axioms AnchoredGap.separation
#print axioms HashedCounts.cast_zero
#print axioms HashedCounts.translate
#print axioms HashedCounts.query
#print axioms HashedCounts.real_iff
#print axioms HashedCounts.dominates
#print axioms HashedCounts.clean
#print axioms HashedCounts.rate
#print axioms MinTrials.le_best
#print axioms MinTrials.best_le
#print axioms MinTrials.best_pos
#print axioms MinTrials.boolean
#print axioms MinTrials.aggregate
#print axioms MinTrials.few
#print axioms DyadicTrials.few
#print axioms DyadicTrials.correct
#print axioms DyadicTrials.same
#print axioms DyadicTrials.bounds
#print axioms DyadicTrials.parameters
#print axioms ConstantBridge.transfer
#print axioms ConstantBridge.choose
#print axioms SupportOracle.refine
#print axioms SupportOracle.transfer
#print axioms RandomQuadratic.probability
#print axioms RandomQuadratic.boolean
#print axioms RandomQuadratic.transfer
#print axioms ConstantBatch.realize
#print axioms ConstantBatch.valid
#print axioms ConstantBatch.card
#print axioms RandomBatch.valid
#print axioms RandomBatch.realize
#print axioms RandomBatch.card
#print axioms RandomBudget.schedule

#check CertifiedQuadratic.certified
#check CertifiedBatch.realize
#check CertifiedBatch.card
#print axioms CertifiedQuadratic.one
#print axioms CertifiedQuadratic.certified
#print axioms RandomResidual.bound
#print axioms CertifiedTrials.decode
#print axioms CertifiedBatch.valid
#print axioms CertifiedBatch.realize
#print axioms CertifiedBatch.card

#check DigitTheorem.two_layers
#check DigitTheorem.no_positions
#check DigitTheorem.with_positions
#check DigitTheorem.cube
#print axioms DigitBudget.dimensions
#print axioms DigitBudget.bound
#print axioms DigitCarry.exists_iff
#print axioms DigitCarry.unique
#print axioms DigitCarry.phase_iff
#print axioms DigitCounts.wraps
#print axioms DigitCounts.counts
#print axioms DigitJob.identity
#print axioms DigitJob.correct
#print axioms DigitNetwork.known
#print axioms DigitNetwork.residues
#print axioms DigitNetwork.two
#print axioms DigitNetwork.discovered
#print axioms DigitNetwork.injective
#print axioms DigitStack.pass_eq
#print axioms DigitStack.eq_solve
#print axioms DigitTheorem.size
#print axioms DigitTheorem.two_layers
#print axioms DigitTheorem.no_positions
#print axioms DigitTheorem.with_positions
#print axioms DigitTheorem.budget
#print axioms DigitTheorem.cube
#print axioms ChannelBatch.realize
#print axioms ChannelFilter.point_le
#print axioms ChannelFilter.size
#print axioms ChannelFilter.coordinate
#print axioms ChannelFilter.correct_id
#print axioms ChannelFilter.wave_perm
#print axioms ChannelFilter.correct
#print axioms ChannelIdentity.pairs
#print axioms ChannelIdentity.singles
#print axioms ChannelLayer.realize
#print axioms ChannelMargins.bound
#print axioms ChannelMargins.half
#print axioms ChannelMatrix.realize
#print axioms ChannelNetwork.perm
#print axioms ChannelNetwork.reindex
#print axioms ChannelNetwork.middle
#print axioms ChannelRead.finish
#print axioms ChannelRead.transfer
#print axioms ChannelRead.recover
#print axioms MatrixPerm.head
#print axioms MatrixPerm.perm
#print axioms Palette.table_eq
#print axioms Palette.covers_list
#print axioms Palette.hit
#print axioms Palette.discover
#print axioms PaletteLayer.correct
#print axioms PaletteMoments.recover
#print axioms PalettePrime.choose
#print axioms PalettePrime.bounds
#print axioms UniqueRank.correct
#print axioms UniqueRank.bijective

#check MomentTheorem.cube
#check MomentTheorem.two_layers
#check MomentExamples.dense
#check MomentExamples.many
#check MomentExamples.obstruction
#print axioms WeightedMargins.bound
#print axioms WeightedEngine.payload_le
#print axioms WeightedEngine.signal_le
#print axioms WeightedEngine.accuracy
#print axioms WeightedEngine.correct_id
#print axioms WeightedEngine.signal_perm
#print axioms WeightedEngine.correct
#print axioms BinomialLift.mod_lift
#print axioms BinomialLift.word_lt
#print axioms BinomialLift.coefficient_lt
#print axioms MomentIdentity.pairs
#print axioms MomentIdentity.singles
#print axioms MomentNetwork.weights_le
#print axioms MomentNetwork.signal_eq
#print axioms MomentNetwork.pairs
#print axioms MomentNetwork.singles
#print axioms MomentDecode.recover
#print axioms MomentDecode.keep
#print axioms MomentDecode.unfilter
#print axioms MomentDecode.support_eq
#print axioms MomentDecode.pairs_eq
#print axioms MomentDecode.target
#print axioms MomentDecode.other
#print axioms MomentMatch.reuse
#print axioms MomentMatch.linear
#print axioms MomentMatch.correct
#print axioms SparseMoments.recover
#print axioms AffineExample.bounds
#print axioms AffineExample.injective
#print axioms AffineExample.support
#print axioms AffineExample.hit_iff
#print axioms BentExample.bounds
#print axioms BentExample.sparse_fails
#print axioms MomentBudget.dimensions
#print axioms MomentBudget.bound
#print axioms MomentSize.valid
#print axioms MomentStack.pass_eq
#print axioms MomentStack.eq_solve
#print axioms MomentTheorem.prime_exists
#print axioms MomentTheorem.size
#print axioms MomentTheorem.with_positions
#print axioms MomentTheorem.two_layers
#print axioms MomentTheorem.no_positions
#print axioms MomentTheorem.budget
#print axioms MomentTheorem.cube
#print axioms MomentExamples.dense
#print axioms MomentExamples.many
#print axioms MomentExamples.obstruction

#check SumsetTheorem.certified
#check SumsetTheorem.cube
#print axioms SumsetPool.room
#print axioms SumsetPool.pool_lower
#print axioms SumsetPool.check_lower
#print axioms SumsetPool.colors_le
#print axioms SelectedSums.sound
#print axioms SelectedSums.report_cases
#print axioms SelectedSums.within
#print axioms SelectedSums.few
#print axioms SumsetTrial.limits
#print axioms SumsetTrial.sound
#print axioms SumsetTrial.local_bound
#print axioms SumsetTrial.probability
#print axioms SumsetTrial.small_sumset
#print axioms SumsetBatch.card
#print axioms SumsetBatch.valid
#print axioms SumsetBatch.room
#print axioms SumsetBatch.entry
#print axioms SumsetBatch.realize
#print axioms DigitParallel.pass_eq
#print axioms DigitParallel.realize
#print axioms DigitParallel.counts
#print axioms SumsetWires.realize
#print axioms SumsetWires.ranked_eq
#print axioms SumsetWires.sound
#print axioms SumsetBudget.bits
#print axioms SumsetBudget.dimensions
#print axioms SumsetBudget.count_le
#print axioms SumsetBudget.bound
#print axioms SumsetBudget.cube
#print axioms SumsetTheorem.certified
#print axioms SumsetTheorem.cube

#check PrefixTheorem.cube
#check PrefixStack.correct
#print axioms PowerBatch.same
#print axioms PowerBatch.slice_id
#print axioms PowerBatch.slice
#print axioms PrefixSums.base
#print axioms PrefixSums.refine
#print axioms PrefixSums.coarse
#print axioms PrefixCheck.width_eq
#print axioms PrefixCheck.exact
#print axioms RowMatch.target
#print axioms RowMatch.other
#print axioms RowMatch.reuse
#print axioms RowMatch.correct
#print axioms PrefixNetwork.measured
#print axioms PrefixNetwork.detects
#print axioms PrefixNetwork.zero
#print axioms PrefixNetwork.correct
#print axioms PrefixStack.pass_eq
#print axioms PrefixStack.run_eq
#print axioms PrefixStack.correct
#print axioms PrefixBudget.dimensions
#print axioms PrefixBudget.bound
#print axioms PrefixTheorem.exact
#print axioms PrefixTheorem.no_positions
#print axioms PrefixTheorem.bound
#print axioms PrefixTheorem.cube

#check CubeModel.unconditional
#check CubeModel.certified
#check CubeModel.small_support
#check CubeGap.exponent
#check CubeGap.separation
#check PortCompiler.output
#check PortTrace.fits
#print axioms AnchorBank.marker
#print axioms AnchorBank.roundoff
#print axioms AnchorBank.error
#print axioms AnchorHead.size
#print axioms AnchorHead.coord_error
#print axioms AnchorHead.error
#print axioms AnchorMatrix.raw
#print axioms AnchorMatrix.keep
#print axioms AnchorMatrix.realize
#print axioms AnchorMatrix.dimensions
#print axioms AnchorRaw.bounds
#print axioms AnchorRaw.scaled
#print axioms AnchorRaw.signal
#print axioms AnchorRaw.exists_zero
#print axioms AnchorRaw.flag
#print axioms CubeChain.safe_net
#print axioms CubeChain.depth_net
#print axioms CubeChain.covered
#print axioms CubeChain.correct
#print axioms CubeChain.counting
#print axioms CubeGap.upper
#print axioms CubeGap.exponent
#print axioms CubeGap.gap
#print axioms CubeGap.separation
#print axioms CubeModel.exists_root
#print axioms CubeModel.root_bounds
#print axioms CubeModel.budget
#print axioms CubeModel.certified
#print axioms CubeModel.unconditional
#print axioms CubeModel.small_support
#print axioms PortAlphabet.size
#print axioms PortAlphabet.mem
#print axioms PortAlphabet.scalar
#print axioms PortAlphabet.pow
#print axioms PortAlphabet.of_query
#print axioms PortAlphabet.of_key
#print axioms PortAlphabet.of_value
#print axioms PortAlphabet.zero
#print axioms PortAlphabet.one
#print axioms PortAlphabet.partial_dot
#print axioms PortAlphabet.head
#print axioms PortAnchor.quant
#print axioms PortAnchor.send
#print axioms PortAnchor.slope
#print axioms PortAnchor.good
#print axioms PortAnchor.realize
#print axioms PortCompiler.length
#print axioms PortCompiler.step
#print axioms PortCompiler.evaluate
#print axioms PortCompiler.output
#print axioms PortCompiler.dimensions
#print axioms PortCompiler.cost
#print axioms PortDense.eval_eq
#print axioms PortDense.wrap_ok
#print axioms PortDense.first_ok
#print axioms PortDense.second_ok
#print axioms PortDense.correct
#print axioms PortGather.bounded
#print axioms PortGather.eq
#print axioms PortGather.wire_eq
#print axioms PortGather.init
#print axioms PortGather.center_eq
#print axioms PortMatrix.primitive
#print axioms PortMatrix.score_eq
#print axioms PortMatrix.routed
#print axioms PortMatrix.raw_eq
#print axioms PortMatrix.realize
#print axioms PortNet.execute_join
#print axioms PortNet.depth_join
#print axioms PortNet.safe_join
#print axioms PortNet.start_safe
#print axioms PortPad.on_image
#print axioms PortPad.outside
#print axioms PortPad.valid
#print axioms PortPad.at_head
#print axioms PortPad.good
#print axioms PortPad.dot_eq
#print axioms PortPad.realize
#print axioms PortSparse.fit_eq
#print axioms PortSparse.correct
#print axioms PortStage.good
#print axioms PortStage.single_safe
#print axioms PortStage.branch_safe
#print axioms PortStage.map_safe
#print axioms PortStage.apply_map
#print axioms PortStage.read_bit
#print axioms PortStage.data_flag
#print axioms PortStage.left
#print axioms PortStage.right
#print axioms PortStage.rect_eq
#print axioms PortTrace.selector
#print axioms PortTrace.input_mem
#print axioms PortTrace.matrix
#print axioms PortTrace.payload
#print axioms PortTrace.block_ok
#print axioms PortTrace.uses
#print axioms PortTrace.fits
#print axioms PortWord.zero
#print axioms PortWord.q_grid
#print axioms PortWord.int_grid
#print axioms PortWord.from_key
#print axioms PortWord.small_nat
#print axioms PortWord.small_zero
#print axioms PortWord.blank_good
#print axioms PortWord.clean_good
#print axioms PortWord.unclean
#print axioms PortWord.gatherQ
#print axioms PortWord.gatherK
#print axioms RankCenter.inverse
#print axioms RankCenter.same
#print axioms RankCenter.copies_le
#print axioms RankCenter.bounded
#print axioms RankCenter.member
#print axioms RankCenter.base_le
#print axioms RankCenter.correct
#print axioms RankCenter.reference
#print axioms RankFourier.four
#print axioms RankFourier.rows
#print axioms RankFourier.stable
#print axioms RankFourier.bank
#print axioms RankFourier.forward_error
#print axioms RankFourier.poly_le
#print axioms RankFourier.approx_act
#print axioms RankFourier.copies
#print axioms RankFourier.allocated
#print axioms RankFourier.payload
#print axioms RankInit.first_eq
#print axioms RankInit.second_eq
#print axioms RankInit.correct
#print axioms RankInit.onto
#print axioms RankInit.at_index
#print axioms RankInit.address
#print axioms RankInit.size_le
#print axioms RankJobs.zero
#print axioms RankJobs.joins
#print axioms RankJobs.pair
#print axioms RankJobs.single
#print axioms RankJobs.identity
#print axioms RankJobs.correct
#print axioms RankMargins.tick
#print axioms RankMargins.unit
#print axioms RankMargins.forward
#print axioms RankMargins.middle
#print axioms RankMargins.backward
#print axioms RankMargins.modulate
#print axioms RankMargins.final
#print axioms RankPacking.cancel
#print axioms RankPacking.pack
#print axioms RankPacking.split
#print axioms RankPacking.unit
#print axioms RankPacking.read
#print axioms RankPacking.write
#print axioms RankReadout.backward
#print axioms RankReadout.size
#print axioms RankReadout.close
#print axioms RankReadout.recover
#print axioms RankStack.lane
#print axioms RankStack.metadata
#print axioms RankStack.mid
#print axioms RankStack.out
#print axioms RankStack.counting
#print axioms SmallBank.sizes
#print axioms SmallBank.top_eq
#print axioms SmallBank.third
#print axioms SmallBank.fourth
#print axioms SmallBank.final
#print axioms SmallCount.after_rank
#print axioms SmallCount.exact
#print axioms SmallCount.cube
#print axioms TrimWire.coord_eq
#print axioms TrimWire.small
#print axioms TrimWire.exact

#check Diversity.maximum
#check Diversity.minimax
#check DiversityScale.regime
#check DiversityScale.exponents
#check DiversityBand.iff_inputs
#check DiversityBand.near
#check DiversityModel.pointwise
#check DiversityModel.band
#check DiversityModel.worst
#check DiversityModel.necessary
#check DiversityGrowth.estimate
#check DiversityGap.local_rates
#check DiversityGap.uniform_rates
#check DiversityGap.separation
#check HistogramGap.unique
#check HistogramMatrix.sandwich
#check HistogramLower.lower
#check HistogramGrid.lower
#check WindowModel.upper
#check WindowModel.lower
#check WindowModel.fixed
#check WindowGap.separation
#check DecisionLower.lower
#check GridMatrix.decision
#check GridMatrix.forced
#check GridAttain.upper
#check GlobalMatch.cube
#print axioms DecisionDense.overlap
#print axioms DecisionDense.few
#print axioms DecisionDense.reuse
#print axioms DecisionDense.strict
#print axioms DecisionLine.first
#print axioms DecisionLine.target
#print axioms DecisionLine.condition
#print axioms DecisionLine.split
#print axioms DecisionLine.diversity
#print axioms DecisionLine.correct
#print axioms DecisionLower.room
#print axioms DecisionLower.reduction
#print axioms DecisionLower.lower
#print axioms DecisionLower.fixed
#print axioms DecisionTags.large
#print axioms DecisionTags.card
#print axioms DecisionTags.no_pair
#print axioms DecisionTags.apart
#print axioms DecisionTags.mixed
#print axioms DecisionTags.inside
#print axioms DecisionTags.image
#print axioms DecisionTags.answer
#print axioms Diversity.exists_square
#print axioms Diversity.square_le
#print axioms Diversity.ratio_le
#print axioms Diversity.local_le
#print axioms Diversity.exists_crossover
#print axioms Diversity.crossover_le
#print axioms Diversity.uniform_le
#print axioms Diversity.local_uniform
#print axioms Diversity.positive
#print axioms Diversity.cap
#print axioms Diversity.maximum
#print axioms Diversity.minimax
#print axioms DiversityBand.slots_le
#print axioms DiversityBand.iff_all
#print axioms DiversityBand.point
#print axioms DiversityBand.near
#print axioms DiversityBand.dyadic_range
#print axioms DiversityBand.attainable
#print axioms DiversityBand.iff_inputs
#print axioms DiversityGap.rate
#print axioms DiversityGap.local_rates
#print axioms DiversityGap.uniform_rates
#print axioms DiversityGap.gap
#print axioms DiversityGap.separation
#print axioms DiversityGrowth.log_bound
#print axioms DiversityGrowth.estimate
#print axioms DiversityGrowth.overhead
#print axioms DiversityModel.band
#print axioms DiversityModel.pointwise
#print axioms DiversityModel.worst
#print axioms DiversityModel.necessary
#print axioms DiversityModel.price_eq
#print axioms DiversityModel.price_le
#print axioms DiversityScale.local_eq
#print axioms DiversityScale.regime
#print axioms DiversityScale.cube
#print axioms DiversityScale.upper
#print axioms DiversityScale.lower
#print axioms DiversityScale.crossover_exact
#print axioms DiversityScale.power_min
#print axioms DiversityScale.exponents
#print axioms DoubleMoments.group
#print axioms DoubleMoments.factorial
#print axioms DoubleMoments.double_eq
#print axioms DoubleMoments.correct
#print axioms GlobalAccess.packed
#print axioms GlobalAccess.exact
#print axioms GlobalAccess.cancel
#print axioms GlobalMatch.digit_zero
#print axioms GlobalMatch.certified
#print axioms GlobalMatch.choose
#print axioms GlobalMatch.cube
#print axioms GlobalReadout.point_eq
#print axioms GlobalReadout.query_eq
#print axioms GlobalReadout.correct
#print axioms GlobalRecover.transient
#print axioms GlobalRecover.accurate
#print axioms GlobalRecover.exact
#print axioms GlobalStep.bound
#print axioms GlobalStep.coarse
#print axioms GlobalStep.base
#print axioms GlobalStep.covers
#print axioms GlobalStep.correct
#print axioms GridAttain.score_nonpos
#print axioms GridAttain.good
#print axioms GridAttain.safe
#print axioms GridAttain.upper
#print axioms GridMatrix.output_eq
#print axioms GridMatrix.natural
#print axioms GridMatrix.support
#print axioms GridMatrix.hit
#print axioms GridMatrix.decision
#print axioms GridMatrix.count
#print axioms GridMatrix.forced
#print axioms GridVisible.split
#print axioms GridVisible.diagonal
#print axioms GridVisible.lower
#print axioms HalfLine.card
#print axioms HalfLine.first
#print axioms HalfLine.onto
#print axioms HalfLine.target
#print axioms HalfLine.promise
#print axioms HalfLine.pair
#print axioms HalfLine.correct
#print axioms HalfLine.split
#print axioms HalfLine.lower
#print axioms HalfTags.limits
#print axioms HalfTags.same
#print axioms HalfTags.valid
#print axioms HalfTags.injective
#print axioms HalfTags.no
#print axioms HalfTags.yes
#print axioms HistogramGap.mem_iff
#print axioms HistogramGap.in_range
#print axioms HistogramGap.total
#print axioms HistogramGap.defects_le
#print axioms HistogramGap.disagreement
#print axioms HistogramGap.recover
#print axioms HistogramGap.unique
#print axioms HistogramGrid.lower
#print axioms HistogramGrid.budget
#print axioms HistogramLower.reduction
#print axioms HistogramLower.lower
#print axioms HistogramMatrix.coord_eq
#print axioms HistogramMatrix.output_eq
#print axioms HistogramMatrix.lower
#print axioms HistogramMatrix.sandwich
#print axioms HistogramModel.output
#print axioms HistogramModel.label_le
#print axioms HistogramModel.allTrace
#print axioms HistogramModel.trace
#print axioms HistogramModel.budget
#print axioms HistogramModel.upper
#print axioms HistogramRead.same
#print axioms HistogramRead.correct
#print axioms HistogramWindow.maximum
#print axioms HistogramWindow.within
#print axioms HistogramWindow.singleton
#print axioms HistogramWindow.bound
#print axioms HistogramWindow.unique
#print axioms MomentSplit.degree
#print axioms MomentSplit.zero
#print axioms MomentSplit.nonzero
#print axioms MomentSplit.action
#print axioms MomentSplit.child
#print axioms MomentSplit.convolution
#print axioms MomentTree.split
#print axioms MomentTree.solve_eq
#print axioms MomentTree.recover
#print axioms OrbitCount.symm
#print axioms OrbitCount.opposite
#print axioms OrbitCount.unswitched
#print axioms OrbitCount.split
#print axioms OrbitCount.detect
#print axioms OrbitFrame.empty_side
#print axioms OrbitFrame.full_side
#print axioms OrbitFrame.supply
#print axioms OrbitFrame.first
#print axioms OrbitInput.split
#print axioms OrbitInput.first
#print axioms OrbitInput.image
#print axioms OrbitInput.diversity
#print axioms OrbitInput.hit
#print axioms OrbitInput.count
#print axioms OrbitTags.small
#print axioms OrbitTags.apart
#print axioms OrbitTags.outside
#print axioms OrbitTags.labels
#print axioms OrbitTags.closed
#print axioms OrbitTags.inside
#print axioms OrbitTags.same
#print axioms OrbitTags.disjoint
#print axioms OrbitTags.injective
#print axioms OrbitTags.mixed
#print axioms OrbitTags.no_double
#print axioms OrbitTags.intersects
#print axioms RationalMoments.merge
#print axioms RationalMoments.degree
#print axioms RationalMoments.agree
#print axioms RationalMoments.coeff_expansion
#print axioms RationalMoments.correct
#print axioms RectTrace.selector
#print axioms RectTrace.input_mem
#print axioms RectTrace.matrix
#print axioms RectTrace.payload
#print axioms RectTrace.block_ok
#print axioms SeriesInverse.coeff_cut
#print axioms SeriesInverse.trim
#print axioms SeriesInverse.improve
#print axioms SeriesInverse.correct
#print axioms SeriesInverse.quotient
#print axioms StrictLine.card
#print axioms StrictLine.first
#print axioms StrictLine.pad
#print axioms StrictLine.neq
#print axioms StrictLine.unique
#print axioms StrictLine.target
#print axioms StrictLine.promise
#print axioms StrictLine.eq
#print axioms StrictLine.correct
#print axioms StrictLine.split
#print axioms StrictLine.lower
#print axioms StrictTags.admitTags
#print axioms StrictTags.sides
#print axioms StrictTags.valid
#print axioms StrictTags.inj
#print axioms StrictTags.no
#print axioms StrictTags.yes
#print axioms WindowGap.slots_le_root
#print axioms WindowGap.price_gap
#print axioms WindowGap.separation
#print axioms WindowModel.output
#print axioms WindowModel.count
#print axioms WindowModel.upper
#print axioms WindowModel.lower
#print axioms WindowModel.fixed
