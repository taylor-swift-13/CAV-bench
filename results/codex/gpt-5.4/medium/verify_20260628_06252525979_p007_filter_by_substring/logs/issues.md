## Current issues

- `symexec` initially failed at `strstr(cur, substring)` because the loop invariant did not preserve the current row as a `store_string` resource or the logical row-shape facts needed for the call precondition.
- The annotated C has been strengthened so `symexec` now reaches file end and regenerates:
  - `p007_filter_by_substring_goal.v`
  - `p007_filter_by_substring_proof_auto.v`
  - `p007_filter_by_substring_goal_check.v`
- Generated manual obligations show the remaining work is in `proof_manual.v`, mainly:
  - extracting `substring_match_z_7` / its negation from `strstr_result`
  - proving `filter_substring_state_7` is preserved/updated across the loop branches
  - discharging the final `problem_7_spec_z` and return witness obligations
- `goal_check.v` currently fails because `p007_filter_by_substring_proof_manual.v` does not yet provide all required manual witness proofs.

## Key compile status

- `deps/p007_filter_by_substring.v`: compiles
- `p007_filter_by_substring_goal.v`: compiles
- `p007_filter_by_substring_proof_auto.v`: compiles
- `p007_filter_by_substring_proof_manual.v`: in progress
- `p007_filter_by_substring_goal_check.v`: fails due to missing manual witness fields

## Reference files used

- `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c`
- `SeparationLogic/examples/QCP_demos_LLM/two_d_char_ptr_array_proof_manual.v`
- `QCP_examples/CAV/verify_20260628_06252525979_p007_filter_by_substring/string.h`
- `SeparationLogic/examples/CAV/verify_20260628_06252525979_p007_filter_by_substring/deps/p007_filter_by_substring.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_06252525979_p007_filter_by_substring/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_06252525979_p007_filter_by_substring/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260628_06252525979_p007_filter_by_substring/logs/agent_last_message_20260628_062525.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
