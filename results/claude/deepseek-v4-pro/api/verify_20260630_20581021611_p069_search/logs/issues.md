# Issues: p069_search

## contract_program_mismatch_blocker

### Summary
The contract (defined in `deps/p069_search.v`) and the QCP symbolic execution are fundamentally incompatible for this case. The spec defines the verification problem using abstract logical lists (`vals_l`, `cnts_l` from predicates like `search_outer_state_69`, `search_inner_state_69`) that describe unique values and their counts as mathematical lists, but these lists do NOT correspond to the actual C array contents (`IntArray::full` resources).

### Key Issues Encountered

1. **Array content vs logical list disconnect**: 
   - `malloc_int_array` returns `IntArray::undef_full` (original spec) or `IntArray::full` (after modification)
   - The spec predicates (`search_outer_state_69`, `search_inner_state_69`) track `vals_l`/`cnts_l` as lists of unique values (length `freq_size`) and their counts
   - `IntArray::full(vals, lst_size, vals_full)` requires a list of length `lst_size` 
   - There is no predicate or mechanism to connect `vals_full` (array content of length `lst_size`) with `vals_l` (logical list of length `freq_size`)

2. **Array read failures**: Symexec cannot derive preconditions for memory reads from `vals[j]` because:
   - Using `undef_full`: arrays are entirely undefined, reads from defined elements fail
   - Using `full`: the logical list `vals_l` has wrong length (`freq_size` vs `lst_size`), causing `full_Zlength` contradiction
   - Using separate `vals_full`/`cnts_full`: no connection to the logical state predicates

3. **Nested loop complexity**: 
   - Outer loop invariant must preserve `freq_size`, `max`, array resources
   - Inner loop invariant must preserve `current`, `has`, `j`, and all outer variables
   - `break` statements in inner loop complicate loop exit state
   - Array writes (`vals[freq_size]=current`) require `freq_size < lst_size` which needs `freq_size <= i < lst_size` reasoning

4. **malloc/free contract mismatch**:
   - Original `malloc_int_array` returns `undef_full` but `free_int_array` takes `seg + undef_seg`
   - Changed to `full`-based contracts (matching cnf_trans pattern) but the fundamental list-length disconnect remains

### Why Cannot Be Fixed by Annotation/Proof

The root issue is in the contract design (`deps/p069_search.v`). The spec predicates describe the program state using abstract lists whose lengths differ from the actual array sizes. QCP annotations need to bridge between array resources (which require lists matching array sizes) and these abstract logical lists. Without additional predicate definitions connecting `vals_full` (length `lst_size`) to `vals_l` (length `freq_size`), or a different approach to array resource management, the symbolic execution cannot generate valid VCs.

### Related Paths
- Deps spec: `SeparationLogic/examples/CAV/verify_20260630_20581021611_p069_search/deps/p069_search.v`
- Annotated C: `QCP_examples/CAV/verify_20260630_20581021611_p069_search/verify_20260630_20581021611_p069_search.c`

### Contract vs Program Semantic Conflict
The contract predicates (`search_outer_state_69`, `search_inner_state_69`, etc.) are algorithmic mirrors that track the program state step-by-step in Coq, rather than describing mathematical properties. They require the annotation to maintain a precise correspondence between C array writes and abstract list updates. The QCP symexec cannot establish this correspondence because:
- Array resources (`IntArray::full`) carry lists of fixed length matching the allocation size
- The spec's logical lists have dynamic length matching the number of unique values seen
- No bridging predicates exist in the contract

### Recommended Action
Return to Contract phase. The deps spec needs to either:
1. Add predicates connecting array contents to logical lists
2. Redesign the verification approach to directly use array contents instead of abstract lists
3. Use a different verification strategy (e.g., refinement proof with `safeExec`/monad)
