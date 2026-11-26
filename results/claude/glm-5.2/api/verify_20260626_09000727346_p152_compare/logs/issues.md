# Issues Log — p152_compare

## Case Overview
- **Input C**: `p152_compare.c` — function computes absolute differences between two equal-length integer arrays.
- **Target function**: `p152_compare`
- **Contract**: Returns IntArray struct whose `data` array contains `abs(game[i] - guess[i])` for each index.

## Issues Encountered

### 1. Missing loop invariant (annotation gap)
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!" at the `for` loop in `p152_compare`.
- **Root cause**: The annotated C had no `Inv Assert` for the loop that writes `data[i] = abs(game[i] - guess[i])`.
- **Fix**: Added a predicate-first loop invariant using `compare_prefix(i, game_l, guess_l, prefix_l)` to track the written prefix, with `IntArray::seg(data, 0, i, prefix_l)` for the written segment and `IntArray::undef_seg(data, i, n)` for the unwritten suffix. Included `@pre` bridges for `game`, `guess`, `game_size`, `guess_size`, and struct field ownership via `data_at`.
- **Key reference**: `QCP_examples/QCP_demos_LLM/array_cases.c` (array_copy1, memset patterns).

### 2. `Zabs` vs `Z.abs` notation
- **Symptom**: Initial proof attempt assumed `Zabs` and `Z.abs` were different symbols.
- **Root cause**: The C annotation declares `Extern Coq (Zabs: Z -> Z)`, but `Zabs` is a Notation for `Z.abs` defined in `SeparationLogic/SeparationLogic/IntLib.v`.
- **Fix**: Used `Zabs` in `match goal` patterns to match hypotheses from the goal file, since `Zabs` unfolds to `Z.abs`.

### 3. Anonymous struct field cancel syntax
- **Symptom**: `cancel (&((retval # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2)` caused a Coq syntax error.
- **Root cause**: The `cancel` tactic has parsing issues with the `"<anonymous struct>"` string in the `sac` scope.
- **Fix**: Used `entailer!.` automation tactic instead of explicit `cancel` for spatial goals involving anonymous struct fields. Reference: `ground_truth_p006_parse_nested_parens` proof.

### 4. `Zlength nil` not automatically simplified for `lia`
- **Symptom**: `lia` failed on `Zlength nil = Zlength (y :: ys)` because `Zlength nil` was not reduced to `0`.
- **Fix**: Used `rewrite Zlength_nil in Hlen` before `lia` to normalize.

### 5. `compare_prefix_list_full` unification
- **Symptom**: `rewrite compare_prefix_list_full` couldn't find `compare_prefix_list (Zlength game_l) ...` when the goal had `compare_prefix_list n ...`.
- **Root cause**: `n` and `Zlength game_l` are not syntactically equal.
- **Fix**: Asserted `n = Zlength game_l` first, then `rewrite Hnlen` in the hypothesis before applying `compare_prefix_list_full`.

## Helper Lemmas Proved
All helper lemmas are proven in `p152_compare_proof_manual.v` (no Admitted):
1. `compare_list_app_single` — `compare_list` distributes over `++` with single-element append.
2. `compare_prefix_list_step` — connects `compare_prefix_list (i+1)` to `compare_prefix_list i ++ [abs(...)]`.
3. `compare_list_length` — `Zlength(compare_list l1 l2) = Zlength l1` when lengths equal.
4. `compare_list_Znth` — element-wise `Znth` of `compare_list` equals `Z.abs` of differences.
5. `compare_prefix_list_full` — `compare_prefix_list (Zlength game) game guess = compare_list game guess`.

## Final Status
All 7 manual proof obligations discharged with real proofs. Full QCP final-check sequence passes.
