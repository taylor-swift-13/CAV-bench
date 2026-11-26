## Issues

- Initial runner audit failed with `proof_manual still has obligations`.
- Root cause: `SeparationLogic/examples/CAV/verify_20260613_23561631152_p159_eat/p159_eat_proof_manual.v` still had 5 `Admitted` lemmas:
  `proof_of_p159_eat_safety_wit_6`,
  `proof_of_p159_eat_safety_wit_10`,
  `proof_of_p159_eat_safety_wit_12`,
  `proof_of_p159_eat_return_wit_1`,
  `proof_of_p159_eat_return_wit_2`.
- Fix:
  proved the three safety witnesses by unfolding `problem_159_pre` and discharging the integer bounds with `lia`;
  proved the two return witnesses by packaging the two written cells into `IntArray.full` using `IntArray.seg_single`, `IntArray.seg_merge_to_seg`, and `IntArray.seg_to_full`, then showing `problem_159_spec`.
- Contract/executable audit remained unchanged; no edits were made to the staged C file.
- Reference cases read before proof repair:
  `QCP_examples/QCP_demos_LLM/sum.c`
  `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  `QCP_examples/QCP_demos_LLM/array_cases.c`
  `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
- Final audit command:
  `bash SeparationLogic/examples/CAV/verify_20260613_23561631152_p159_eat/run_audit.sh`
  returned success.
- Cleanup:
  removed generated `.aux` files for this case;
  `logs/.tmp` still contains tool-managed busy mount directories (`.agents`, `.codex`, synthetic mount targets) recreated by the exec sandbox during cleanup attempts.

Final Result: Success
