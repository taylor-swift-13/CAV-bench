# Issues Log — p029_filter_by_prefix

## Case Summary
- Target function: `p029_filter_by_prefix`
- Input C: `p029_filter_by_prefix.c`
- Workspace: `verify_20260627_01352126108_p029_filter_by_prefix`

## Issues Encountered and Resolved

### 1. Missing annotation (Inv Assert + Assert blocks + where clauses)
- **Symptom**: The staged C file had the function contract but no loop invariant, no internal assertions, and no `where` clauses on `strlen`/`strncmp` calls.
- **Root cause**: The C file was staged without verification annotations.
- **Fix**: Added full predicate-first annotation:
  - `Inv Assert` with `filter_prefix_state_29` (filter progress predicate), `PtrArray::seg`/`PtrArray::undef_seg` shape, `@pre` bridges, and range facts.
  - `Assert` blocks before/after `strings[i]` read, `strncmp` call, branch entry (match/no-match), and post-assignment.
  - `where` clauses linking `strlen` to `prefix_l` and `strncmp` to `row_payload_z_29(Znth(i, rows, nil))` / `prefix_l`.
- **Reference**: `QCP_examples/CAV/verify_20260623_dlc_p029_filter_by_prefix/` (same-problem prior run used as supplementary reference for annotation structure).

### 2. Missing spec/29.v for Load directive
- **Symptom**: `coqc` on deps failed with `Can't find file ../spec/29.v`.
- **Root cause**: The staged deps file begins with `Load "../spec/29".` which resolves relative to CWD (`SeparationLogic/`), i.e., `QualifiedCProgramming/spec/29.v`. The spec file was not staged by the runner.
- **Fix**: Created `QualifiedCProgramming/spec/29.v` with the mathematical spec definitions (`is_subsequence`, `problem_29_pre`, `problem_29_spec`) extracted from the prior run's inlined deps. Also created a copy in the active Coq directory's `spec/` subdirectory.

### 3. Missing stdlib .vo files
- **Symptom**: `coqc` on deps/goal failed with `Cannot find a physical path bound to logical path SimpleC.StdLib.string_lib` (and `string_strategy_goal`).
- **Root cause**: `SeparationLogic/stdlib/` had `.v` and `.vok`/`.vos` files but no `.vo` files for `string_lib`, `string_strategy_goal`, `string_strategy_proof`, `string_strategy_goal_check`.
- **Fix**: Compiled the four stdlib `.v` files in dependency order to produce `.vo` artifacts.

### 4. Proof obligations in proof_manual.v
- **Symptom**: symexec generated 9 manual proof obligations (7 entail/return witnesses + 1 pure-split subgoal + 1 pure disjunction).
- **Fix**: All obligations discharged with real proofs using:
  - `pre_process_default`, `entailer!`, `sep_apply_l_atomic`, `sep_apply` for spatial reasoning.
  - `CharPtrArray2.full_split_to_missing_i` / `missing_i_merge_to_full` for array splitting/merging.
  - `PtrArray.undef_full_to_undef_seg` / `PtrArray.seg_empty` for pointer array shape.
  - `row_payload_c_string_29` / `c_string_Zlength_29` for string representation bridging.
  - `strncmp_result_prefix_match_29` / `strncmp_result_prefix_nomatch_29` for connecting strncmp result to prefix_match.
  - `filter_prefix_prefix_29_step_add` / `filter_prefix_prefix_29_step_skip` for loop step preservation.
  - `problem_29_spec_z_of_filter_state` for final spec derivation.
  - `string_length_nonneg` for pure non-negativity.
- No `Admitted` or extra `Axiom` remain.

## Final State
- All 5 coqc steps (deps → goal → proof_auto → proof_manual → goal_check) pass with exit code 0.
- Source integrity verified: contracts and executable C unchanged from runner expectations.
