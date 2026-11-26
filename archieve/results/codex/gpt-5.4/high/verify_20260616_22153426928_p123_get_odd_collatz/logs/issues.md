## Issues

- Initial audit failure:
  `linux-binary/symexec` failed on `QCP_examples/CAV/verify_20260616_22153426928_p123_get_odd_collatz/verify_20260616_22153426928_p123_get_odd_collatz.c:92`
  with `Error: Lack of assertions in some paths for the loop!`

- Annotation fix applied to the active QCP C file:
  added a loop invariant for `while (n != 1)` that tracks
  `odd_collatz_prefix(n@pre, n, output_l)`,
  `output_size == Zlength(output_l)`,
  the `IntArray::seg(data, 0, output_size, output_l) * IntArray::undef_seg(data, output_size, 1024)` split,
  and the `out->data` / `out->size` field resources.

- Intermediate annotation mistakes fixed during symexec iteration:
  replaced the invalid annotation syntax `n != 1 -> output_size < 1024`
  with `n == 1 || output_size < 1024`;
  removed invalid `out@pre` / `data@pre` references on local variables.

- Symexec status after the annotation fix:
  `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260616_22153426928_p123_get_odd_collatz/verify_20260616_22153426928_p123_get_odd_collatz.c --no-exec-info`
  now reaches `End of symbolic execution of function p123_get_odd_collatz`
  and regenerates `p123_get_odd_collatz_goal.v`, `p123_get_odd_collatz_proof_auto.v`,
  `p123_get_odd_collatz_proof_manual.v`, and `p123_get_odd_collatz_goal_check.v`.

- Manual proof skeleton status:
  regenerated `SeparationLogic/examples/CAV/verify_20260616_22153426928_p123_get_odd_collatz/p123_get_odd_collatz_proof_manual.v`
  after removing the empty file that blocked symexec from updating it.
  The file no longer contains `Admitted`, `admit`, `Abort`, or `Axiom` text.

- Current official audit blocker:
  `bash SeparationLogic/examples/CAV/verify_20260616_22153426928_p123_get_odd_collatz/run_audit.sh`
  now fails in the first `coqc` step because the staged bare spec dependency is missing:
  `SeparationLogic/examples/CAV/verify_20260616_22153426928_p123_get_odd_collatz/deps/p123_get_odd_collatz.v`

- Exact compile failure from the official audit command:
  `Warning: Cannot open examples/CAV/verify_20260616_22153426928_p123_get_odd_collatz/deps`
  `Error: Can't find file ./examples/CAV/verify_20260616_22153426928_p123_get_odd_collatz/deps/p123_get_odd_collatz.v`

- Scope/boundary note:
  the missing `deps/` tree is runner-staged and explicitly marked read-only / not agent-writable in the prompt,
  so this blocker cannot be repaired inside the allowed write boundary.

- Reference cases and docs actually read for this case:
  `QCP_examples/QCP_demos_LLM/majorityElement.c`
  `QCP_examples/QCP_demos_LLM/sortArray.c`
  `QCP_examples/QCP_demos_LLM/sortArray2.c`
  `tutorial/T4-symbolic-execution.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_22153426928_p123_get_odd_collatz/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_22153426928_p123_get_odd_collatz/logs/agent_last_message_20260616_221534.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
