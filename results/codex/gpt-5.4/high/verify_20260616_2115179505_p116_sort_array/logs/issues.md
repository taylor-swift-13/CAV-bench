## Issues

- Symexec initial failure:
  `linux-binary/symexec` first failed on `QCP_examples/CAV/verify_20260616_2115179505_p116_sort_array/verify_20260616_2115179505_p116_sort_array.c:104` with `Error: Lack of assertions in some paths for the loop`.
  Resolution: added full `Inv Assert` blocks for the copy loop, bit-count loop, inner bit-count `while`, outer sort loop, inner sort loop, and a final `Assert` before `free_int_array`.

- Symexec follow-up failure:
  After the first annotation pass, symexec failed at the swap block with `cannot find the program variable m in assertion`.
  Resolution: added live-local coverage for `m` in the sorting-loop invariants and final assertion.

- Symexec follow-up failure:
  After the second annotation pass, symexec failed at function return with `Fail to Remove Memory Permission of i`.
  Resolution: added `i == arr_size` to the final `Assert`.

- Current blocker:
  The required audit script now passes source integrity and symexec, but fails at the first dependency-ordered `coqc` step because the runner-staged read-only deps artifact is missing.
  Command:
  `cd SeparationLogic && coqc -Q examples/CAV/verify_20260616_2115179505_p116_sort_array/deps '' ... examples/CAV/verify_20260616_2115179505_p116_sort_array/deps/p116_sort_array.v`
  Error:
  `Cannot open examples/CAV/verify_20260616_2115179505_p116_sort_array/deps`
  `Can't find file ./examples/CAV/verify_20260616_2115179505_p116_sort_array/deps/p116_sort_array.v`
  This is not a `contract_program_mismatch_blocker`; it is a missing runner-owned read-only dependency outside the allowed write boundary.

- Official references read for this case:
  `QCP_examples/QCP_demos_LLM/sortArray.c`
  `QCP_examples/QCP_demos_LLM/sortArray3.c`
  `SeparationLogic/examples/QCP_demos_LLM/sortArray_lib.v`
  `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`
  `SeparationLogic/examples/QCP_demos_LLM/sortArray3_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_2115179505_p116_sort_array/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_2115179505_p116_sort_array/logs/agent_last_message_20260616_211518.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
