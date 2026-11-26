## Issues

- Symexec initially failed at `QCP_examples/CAV/verify_20260616_17540117811_p088_sort_array/verify_20260616_17540117811_p088_sort_array.c:97` with `Error: Lack of assertions in some paths for the loop!`.
- Fix applied in the active QCP mirror:
  - Added a copy-loop `Inv Assert`.
  - Added a post-copy full `Assert` so `sort_int_array(data, array_size)` receives its exact precondition.
  - Added reverse-loop branch-local framing plus a reverse-loop `Inv Assert`.
  - Added the guard-conditioned bound fact `(i < array_size / 2 => 0 <= i && i < array_size)` inside the reverse-loop invariant.
- After those edits, `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260616_17540117811_p088_sort_array/verify_20260616_17540117811_p088_sort_array.c --no-exec-info` reached `End of symbolic execution of function p088_sort_array`.
- `p088_sort_array_proof_manual.v` is still empty, so no manual VC was introduced by the final symexec state in this mirror.
- Final blocker is not annotation/proof: `bash SeparationLogic/examples/CAV/verify_20260616_17540117811_p088_sort_array/run_audit.sh` fails in the first `coqc` step because the runner-staged read-only dependency file is missing:
  - expected path: `SeparationLogic/examples/CAV/verify_20260616_17540117811_p088_sort_array/deps/p088_sort_array.v`
  - audit log reports:
    - `Cannot open examples/CAV/verify_20260616_17540117811_p088_sort_array/deps`
    - `Can't find file ./examples/CAV/verify_20260616_17540117811_p088_sort_array/deps/p088_sort_array.v`
- This is an environment/staging blocker under the current task boundary, because `deps/` is runner-owned read-only input and must not be authored by the agent.

## References Used

- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/QCP_demos_LLM/sortArray2.c`
- `QCP_examples/QCP_demos_LLM/sortArray3.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_17540117811_p088_sort_array/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_17540117811_p088_sort_array/logs/agent_last_message_20260616_175401.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
