# Issues Log: p142_sum_squares

## Case Summary
- **Function**: `p142_sum_squares` — computes an index-dependent transformed sum over an integer array.
- **Verification mode**: Direct proof (separation logic).
- **Target**: `QCP_examples/CAV/verify_20260722_07153318895_p142_sum_squares/verify_20260722_07153318895_p142_sum_squares.c`

## Annotation
- Loop invariant `sum == transformed_prefix_sum(i, input_l)` connects the running sum to the mathematical prefix-sum specification.
- Precondition `sum_squares_int_range(input_l)` ensures all intermediate overflow checks are satisfiable.
- `problem_142_spec(input_l, __return)` asserts the final return equals `transformed_sum_from input_l 0`.

## Symexec
- Symexec ran successfully, generating `p142_sum_squares_goal.v`, `p142_sum_squares_proof_auto.v`, `p142_sum_squares_proof_manual.v`, and `p142_sum_squares_goal_check.v`.
- 11 manual proof obligations: 6 safety, 4 entailment, 1 return.

## Manual Proofs
- **Safety witnesses (6)**: `safety_wit_6, 7, 11, 12, 13, 17` — overflow bounds for `sum + x*x`, `x*x`, `sum + x*x*x`, `x*x*x`, `x*x`, `sum + x`. Proved using `sum_squares_int_range` facts and `nia` (nonlinear arithmetic).
- **Entailment witnesses (4)**: `entail_wit_1` (loop init: `0 = transformed_prefix_sum 0 l`), `entail_wit_2_1` (step i%3==0), `entail_wit_2_2` (step i%4==0 && i%3!=0), `entail_wit_2_3` (else). Proved using `transformed_prefix_sum_step` and `tv_rem3_zero` / `tv_rem3_nz_rem4_zero` / `tv_rem3_nz_rem4_nz`.
- **Return witness (1)**: `return_wit_1` — from `i = lst_size = Zlength input_l`, uses `sublist_zero_Zlength` to conclude `problem_142_spec`.

## Helper Lemmas (in proof_manual.v)
- `tsf_cons`, `tsf_nil`, `transformed_sum_from_app`, `transformed_prefix_sum_step`, `sublist_zero_Zlength`, `tv_rem3_zero`, `tv_rem3_nz_rem4_zero`, `tv_rem3_nz_rem4_nz` — all fully proven, no `Admitted`.

## Issues Encountered
- Hypothesis names from `match goal with` don't persist across separate `Ltac` calls chained with `;`. Fixed by combining extract+convert+rewrite+solve into a single `match goal with` block for safety witnesses.
- `Z.rem` pattern matching works for `%` notation hypotheses after `dump_pre_spatial`.
- `transformed_prefix_sum` must be unfolded before `sublist_zero_Zlength` can rewrite inside it.
- `nia` (not `lia`) required for nonlinear bounds involving `x * x` and `x * x * x`.

## Final Result: Success
