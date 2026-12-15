import CountBlock
import Count3Algo
import CountComplexity

/-!
# CountAxioms: Axiom Audit Report for CountLean

Prints the Lean axiom dependencies of every major theorem in `CountBlock`,
`Count3Algo`, and `CountComplexity`. Expected axioms are strictly standard
Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) without custom axioms.
-/

-- CountBlock: reusable unordered-block sum identity & interval partitions
#print axioms CountLean.blockScanSum_eq_sum_mul
#print axioms CountLean.blockScanSum_eq_card_pairs
#print axioms CountLean.sum_indexedBlocks_blockScanSum
#print axioms CountLean.sum_indexedBlocks_blockScanSum_of_cover_right
#print axioms CountLean.sum_unorderedBlocks_blockScanSum
#print axioms CountLean.sum_indexedBlocks_add_eq_target
#print axioms CountLean.sum_unorderedBlocks_add_eq_target
#print axioms CountLean.sum_indexedBlocks_count3Raw
#print axioms CountLean.sum_indexedBlocks_count3Spec
#print axioms CountLean.sum_unorderedBlocks_count3Spec
#print axioms CountLean.natBlock_pairwiseDisjoint
#print axioms CountLean.natBlock_biUnion
#print axioms CountLean.natBlock_card_le
#print axioms CountLean.zmodBlock_pairwiseDisjoint
#print axioms CountLean.zmodBlock_cover
#print axioms CountLean.zmodBlock_card_le
#print axioms CountLean.sum_zmodBlocks_count3Spec

-- Count3Algo: executable array-backed blocking algorithm & correctness
#print axioms CountLean.fillBlockTable_size
#print axioms CountLean.fillBlockTable_getD
#print axioms CountLean.fillBlockTable_entry_le
#print axioms CountLean.scanBlockTable_eq_blockScanSum_nat
#print axioms CountLean.scanBlockTable_eq_blockScanSum_zmod
#print axioms CountLean.count3BlockedRaw_eq_count3Raw
#print axioms CountLean.count3Blocked_eq_count3Spec
#print axioms CountLean.count3BlockedNat_eq_count3SpecNat
#print axioms CountLean.count3BlockedRaw_le_sq
#print axioms CountLean.count3Blocked_lt
#print axioms CountLean.count3Naive_eq_count3Spec
#print axioms CountLean.count3Blocked_eq_count3Naive
#print axioms CountLean.count3Blocked_fullTable_eq_spec

-- CountComplexity: finite complexity inequalities & asymptotic witnesses for B = ceil(sqrt n)
#print axioms CountLean.ceilSqrt_eq_natCeil_realSqrt
#print axioms CountLean.numBlocks_ceilSqrt_le
#print axioms CountLean.fillBlockTable_space_eq
#print axioms CountLean.fillBlockTable_entry_lt_two_pow_bitWidth
#print axioms CountLean.scanSteps_eq_loop_lengths
#print axioms CountLean.totalSteps_eq_loop_lengths
#print axioms CountLean.tableSpace_mul_numBlocks_lt
#print axioms CountLean.tableSpace_mul_scanSteps_le
#print axioms CountLean.scanSteps_general_lt
#print axioms CountLean.totalSteps_general_lt
#print axioms CountLean.count3Blocked_ceilSqrt_correct
#print axioms CountLean.tableSpace_ceilSqrt_le_nat
#print axioms CountLean.scanSteps_ceilSqrt_le_nat
#print axioms CountLean.totalSteps_ceilSqrt_le_nat
#print axioms CountLean.tableSpace_ceilSqrt_le_two_sqrt
#print axioms CountLean.tableSpace_ceilSqrt_le_two_rpow
#print axioms CountLean.scanSteps_ceilSqrt_le_four_rpow
#print axioms CountLean.totalSteps_ceilSqrt_le_nine_rpow
#print axioms CountLean.tableBitSpace_ceilSqrt_le
#print axioms CountLean.tableSpace_ceilSqrt_isBigO_rpow_half
#print axioms CountLean.scanSteps_ceilSqrt_isBigO_rpow_three_halves
#print axioms CountLean.totalSteps_ceilSqrt_isBigO_rpow_three_halves
#print axioms CountLean.tableSpace_ceilSqrt_isLittleO_id
#print axioms CountLean.totalSteps_ceilSqrt_isLittleO_sq
#print axioms CountLean.tableBitSpace_ceilSqrt_isLittleO_id
#print axioms CountLean.count3_blocking_beats_dichotomy
