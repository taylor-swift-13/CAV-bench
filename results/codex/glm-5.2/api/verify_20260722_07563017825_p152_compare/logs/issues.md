# Issues Log: p152_compare

## Case
- C file: `QCP_examples/CAV/verify_20260722_07563017825_p152_compare/verify_20260722_07563017825_p152_compare.c`
- Coq dir: `SeparationLogic/examples/CAV/verify_20260722_07563017825_p152_compare/`
- Mode: direct proof
- Function: `p152_compare` (element-wise abs(game[i] - guess[i]) into output array)

## Reference examples used
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v` — seg/undef_seg/full spatial patterns, seg_to_full, undef_seg_empty, cancel, split_pures/dump_pre_spatial
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v` — abs_return_wit_1/2 proof pattern (Z.abs_eq, Z.abs_neq, change Zabs to Z.abs)

## Issue 1: Missing length facts in loop invariant (annotation)
- **Symptom**: safety_wit_5 and partial_solve_wit_5_pure preconditions lacked `game_size_pre = Zlength game_l`, needed to apply `compare_int_range` (requires `0 <= i < Zlength game_l`). return_wit_1 lacked `n = Zlength game_l` for `compare_prefix_to_spec_local`.
- **Root cause**: Loop invariant had `n == game_size && n == guess_size` but not `game_size == Zlength(game_l) && guess_size == Zlength(guess_l)`.
- **Fix**: Added `game_size == Zlength(game_l) && guess_size == Zlength(guess_l)` to the `Inv Assert` in the C file. Re-ran symexec to regenerate goal/proof_auto/proof_manual files.
- **Impact**: Changed witness preconditions; required full rewrite of proof_manual.v.

## Issue 2: `by simpl` not closing goals (helper lemmas)
- **Symptom**: `compare_list_length_local` and `compare_list_nth_local` failed at `assert (Hcl : ...) by simpl` with "Proof is not complete".
- **Root cause**: `simpl` reduces `compare_list (x :: l1') (y :: l2')` but does not apply `reflexivity` to close the goal.
- **Fix**: Changed `by simpl` to `by (simpl; reflexivity)`.

## Issue 3: `Znth_cons_succ` does not exist (helper lemma)
- **Symptom**: `compare_list_nth_local` referenced `Znth_cons_succ` which is not in the environment.
- **Root cause**: The correct lemma name is `Znth_cons` (from ListLib).
- **Fix**: Replaced `Znth_cons_succ` with `Znth_cons`. Side condition `n > 0` discharged by `lia`.

## Issue 4: `simpl in Hrange` does not reduce `Zlength (@nil Z)` in hypotheses
- **Symptom**: `simpl in Hrange. lia` in `compare_list_nth_local` base case failed with "Cannot find witness".
- **Root cause**: `simpl in Hrange` does not reduce `Zlength (@nil Z)` to `0` in a hypothesis context, so `lia` treats it as opaque.
- **Fix**: Replaced with `change (Zlength (@nil Z)) with 0 in Hrange. lia`.

## Issue 5: `split_pure_spatial` fails for pure-only RHS (witness proofs)
- **Symptom**: safety_wit_5 and partial_solve_wit_5_pure failed with "RHS must be (pure && spatial) or (spatial && pure)".
- **Root cause**: These witnesses have pure-only postconditions (no spatial on RHS).
- **Fix**: Used `split_pures` directly (without `split_pure_spatial`). `pre_process` frames out the spatial resources automatically.

## Issue 6: `subst i` not rewriting spatial in sac scope (return_wit_1)
- **Symptom**: `subst i; rewrite IntArray.undef_seg_empty` failed with "Found no subterm matching IntArray.undef_seg ?a ?z ?z".
- **Root cause**: `subst i` did not replace `i` with `n` in the `sac`-scope spatial assertion `IntArray.undef_seg data_2 i n`.
- **Fix**: Replaced `subst i` with `rewrite Hi in *` which explicitly rewrites `i` to `n` everywhere.

## Issue 7: `apply compare_prefix_to_spec_local` could not infer `n`
- **Symptom**: `apply compare_prefix_to_spec_local` on goal `problem_152_spec game_l guess_l output_prefix` failed with "Unable to find an instance for the variable n".
- **Root cause**: The lemma's `forall n` is not determined by the goal `problem_152_spec game guess output`.
- **Fix**: Used `apply (compare_prefix_to_spec_local n)` to provide `n` explicitly.

## Final state
- 7 helper lemmas: `Zlength_sublist_0_local`, `compare_list_app_local`, `compare_list_length_local`, `compare_list_nth_local`, `compare_prefix_0_local`, `compare_prefix_step_local`, `compare_prefix_to_spec_local`
- 7 witness proofs: `abs_return_wit_1`, `abs_return_wit_2`, `safety_wit_5`, `partial_solve_wit_5_pure`, `entail_wit_1`, `entail_wit_2`, `return_wit_1`
- No `Admitted` or `Axiom` in proof_manual.v
- Full compilation sequence (deps → goal → proof_auto → proof_manual → goal_check) passes

Final Result: Success
