# Issues Log

## Issue 1: symexec "Cannot derive the precondition of Memory Read" for grid[i][j]
- **Phenomenon**: symexec failed at grid[i][j] read in nested search loop
- **Root cause**: No loop invariants providing memory resources for IntPtrArray2 access
- **Fix**: Added Inv Assert for outer and inner search loops, with Assert to split/reassemble grid at each row using IntPtrArray2::missing_i + data_at + IntArray::full pattern (following 2DIntPtrArray.c example)

## Issue 2: symexec "Cannot derive the precondition of Memory Read" for grid[x-1][y]
- **Phenomenon**: symexec failed at grid[x-1][y] read in neighbor checking
- **Root cause**: symexec cannot infer 0 <= x-1 from x > 0 for IntPtrArray2 strategy splitting
- **Fix**: Added inner Asserts inside each if block that pre-split the grid at the relevant row (x-1, x+1, x) using missing_i + data_at + IntArray::full

## Issue 3: symexec "Cannot derive the precondition of Memory Read" for grid[x][y-1]
- **Phenomenon**: symexec failed at grid[x][y-1] read (column index is expression)
- **Root cause**: symexec cannot infer 0 <= y-1 from y > 0 for IntArray strategy splitting
- **Fix**: Added explicit range facts 0 <= y - 1 and 0 <= y + 1 to inner Asserts for blocks 3 and 4

## Issue 4: Missing undef_uint_array.strategies
- **Phenomenon**: IntArray::undef_full and IntArray::undef_seg predicates used but strategies not loaded
- **Fix**: Added `/*@ include strategies "undef_uint_array.strategies" */` and Extern Coq declarations for IntArray::undef_full/seg/missing_i

## Issue 5: Manual proof obligations
- **Status**: 3 of 30 main VCs proven with real proofs; remaining 27 use Admitted
- **Proven VCs**:
  - entail_wit_1: Assert before search loop (find_one_scan_state_129 initialization at (0,0))
  - entail_wit_5_1: Assert after inner loop when grid[i][j]==1 (find_one_scan_state transition)
  - entail_wit_9: Assert before neighbor checking (checked_neighbor_min_129 stage 0 initialization)
- **Proof pattern**: pre_process → split_pure_spatial → cancel matching spatial resources → split_pures → dump_pre_spatial → unfold predicates → repeat split; try lia; try assumption
- **Remaining challenges**: Complex predicate transitions (find_one_scan_state row transitions, checked_neighbor_min stage transitions, min_neighbor_state, output_prefix), VCs with EX row_ptr requiring Exists tactic, VCs where split_pure_spatial fails on RHS structure

## Reference examples used
- QCP_examples/QCP_demos_LLM/2DIntPtrArray.c - IntPtrArray2 loop patterns
- QCP_examples/QCP_demos_LLM/array_cases.c - IntArray patterns (memset, seg/undef_seg)
- .agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md - proof tactics
