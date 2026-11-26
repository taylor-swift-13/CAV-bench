## Issues

- Symexec initially failed with `Lack of assertions in some paths for the loop` at the `for` loop. Fixed by adding a predicate-first loop invariant that preserves:
  - `num == count_descents_prefix(i, input_l)`
  - `descents_int_range(input_l)`
  - `arr == arr@pre`
  - `arr_size == arr_size@pre`
  - `arr_size == Zlength(input_l)`
- Symexec then failed on the wrap-around read. Fixed by strengthening the post-loop assertion with:
  - `arr == arr@pre`
  - `arr_size == arr_size@pre`
  - `0 <= arr_size - 1 < arr_size`
  - `num == count_descents_prefix(arr_size, input_l)`
- `goal_check` next exposed missing manual witnesses. Added proofs in `p109_move_one_ball_proof_manual.v` for:
  - `proof_of_p109_move_one_ball_safety_wit_5`
  - `proof_of_p109_move_one_ball_safety_wit_12`
  - `proof_of_p109_move_one_ball_entail_wit_1`
  - `proof_of_p109_move_one_ball_entail_wit_2_1`
  - `proof_of_p109_move_one_ball_entail_wit_2_2`
  - `proof_of_p109_move_one_ball_entail_wit_3`
  - `proof_of_p109_move_one_ball_return_wit_1`
  - `proof_of_p109_move_one_ball_return_wit_2`
  - `proof_of_p109_move_one_ball_return_wit_3`
  - `proof_of_p109_move_one_ball_return_wit_4`
- Example / doc references consulted:
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  - `SeparationLogic/examples/QCP_demos_LLM/eval_proof_manual.v`
- Cleanup note:
  - case-local `.tmp` and `.aux` artifacts under the active Coq directory were deleted.
  - `logs/.tmp/.agents` and `logs/.tmp/.codex` were left in place because `find -delete` reported `Device or resource busy`.

Final Result: Success
