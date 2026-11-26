## Issues

- `qcp-mcp` / `rocq-mcp` were not callable in this session, so the case followed the official phase order with a `symexec` / `coqc` fallback loop on the active QCP mirror.
- Initial `symexec` on `QCP_examples/CAV/verify_20260710_15425727912_p159_eat/verify_20260710_15425727912_p159_eat.c` succeeded without annotation changes.
- Generated manual obligations were:
  - `p159_eat_safety_wit_6`
  - `p159_eat_safety_wit_10`
  - `p159_eat_safety_wit_12`
  - `p159_eat_return_wit_1`
  - `p159_eat_return_wit_2`
- The three safety witnesses were discharged by unfolding `problem_159_pre` and solving integer bounds with `lia`.
- The two return witnesses were discharged by constructing the concrete output list and rebuilding `IntArray.full` from two stores using:
  - `IntArray.seg_single`
  - `IntArray.seg_merge_to_seg`
  - `IntArray.seg_to_full`
- Official examples consulted before/proving:
  - `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_LLM/sortArray.c`
  - `SeparationLogic/examples/QCP_demos_LLM/int_array_strategy_proof.v`
  - `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/kmp_rel_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`
- Final ordered checks passed on the active mirror:
  - `deps/p159_eat.v`
  - `p159_eat_goal.v`
  - `p159_eat_proof_auto.v`
  - `p159_eat_proof_manual.v`
  - `p159_eat_goal_check.v`
- Cleanup note:
  - Case-local `.aux` files were deleted.
  - `logs/.tmp` keeps Codex sandbox mount directories that are recreated by shell execution in this session and were `Device or resource busy` when targeted for removal; they are environment artifacts rather than proof scratch created by the case files.

Final Result: Success
