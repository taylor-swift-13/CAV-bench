# Issues

- Initial symexec failed at `verify_20260621_03064420126_p109_move_one_ball.c:36` with `Lack of assertions in some paths for the loop`.
- Fixed by adding a predicate-first loop invariant preserving `IntArray::full(arr, arr_size, input_l)` and stating `num == count_descents_prefix(i, input_l)`.
- `goal_check` then exposed manual obligations omitted from `proof_auto`: safety witnesses `5`, `12`, loop entail witnesses `1`, `2_1`, `2_2`, and return witnesses `1` through `4`.
- Fixed in `p109_move_one_ball_proof_manual.v` with direct proofs from `descents_int_range`, `count_descents_prefix`, `cyclic_descents`, and `problem_109_spec`.
- References used: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`, `QCP_examples/QCP_demos_LLM/array_cases.c`, and `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`.
- Cleanup note: ordinary `.aux`, `.vo`, `.vos`, `.vok`, `.glob`, and case `.tmp` backup files were removed. `logs/.tmp` contains environment-managed busy mount scaffolding (`.agents`, `.codex`, synthetic mount targets) that could not be deleted from this session.

Final Result: Success
