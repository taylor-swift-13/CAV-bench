## Issues

1. `symexec` initially failed with `Lack of assertions in some paths for the loop` at the `for` loop in `verify_20260709_1634436906_p109_move_one_ball.c`.
Fix:
Added a loop invariant and branch assertions that connect `num` to `count_descents_prefix` and `cyclic_descents`.

2. The first annotation revision then failed with `Fail to Remove Memory Permission of i`.
Fix:
Kept the live locals `i` and `num` in the end-of-function full assertions so QCP could discharge local-variable cleanup.

3. `symexec` left `p109_move_one_ball_proof_manual.v` untouched because the file already existed.
Fix:
Used the generated `p109_move_one_ball_goal.v`/`p109_move_one_ball_proof_auto.v` as the source of truth and filled the manual witness proofs directly in `p109_move_one_ball_proof_manual.v`.

4. `goal_check.v` first failed with an inconsistent-assumptions error after the regenerated `goal.v`.
Fix:
Recompiled in dependency order and then removed duplicate return-witness lemmas from `p109_move_one_ball_proof_manual.v` because regenerated `proof_auto.v` already exports them.

## References Used

- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_lib.v`
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/QCP_demos_LLM/sortArray3.c`

## Final Status

- Annotated C updated and `symexec` reaches the end of `p109_move_one_ball`.
- `deps/p109_move_one_ball.v`, `p109_move_one_ball_goal.v`, `p109_move_one_ball_proof_auto.v`, `p109_move_one_ball_proof_manual.v`, and `p109_move_one_ball_goal_check.v` compile in the required order.
- `p109_move_one_ball_proof_manual.v` contains only witness proofs and has no `Admitted` or extra `Axiom`.

Final Result: Success
