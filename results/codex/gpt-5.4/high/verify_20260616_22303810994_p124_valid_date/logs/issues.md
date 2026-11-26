## Issues

- Symexec initially failed at `QCP_examples/CAV/verify_20260616_22303810994_p124_valid_date/verify_20260616_22303810994_p124_valid_date.c:60` with `Cannot derive the precondition of function strlen`.
  Resolution: added `/*@ where l = l, n = len */` to the `strlen(date)` call so the callee's `With l n` parameters are instantiated from the caller contract.

- After that, symexec failed at `...p124_valid_date.c:65` with `Error: Lack of assertions in some paths for the loop!`.
  Resolution: added a `for`-loop `Inv Assert` that preserves `CharArray::full(date, len + 1, app(l, cons(0, nil)))`, `0 <= i <= 10`, `n == len == 10`, and the processed-prefix format property:
  processed positions `2` and `5` are `'-'` (`45`), while every other processed position is an ASCII digit (`48..57`).

- Current blocker is external to annotation/proof:
  `bash SeparationLogic/examples/CAV/verify_20260616_22303810994_p124_valid_date/run_audit.sh` now runs symexec to function end, generates `p124_valid_date_goal.v`, `p124_valid_date_proof_auto.v`, `p124_valid_date_goal_check.v`, and leaves `p124_valid_date_proof_manual.v` empty, but the audit then fails at the first dependency-ordered coqc step because the runner-staged deps directory is missing.
  Evidence from `logs/agent_audit.log`:
  `Cannot open examples/CAV/verify_20260616_22303810994_p124_valid_date/deps`
  `Can't find file ./examples/CAV/verify_20260616_22303810994_p124_valid_date/deps/string_bridge.v`
  This is not a `contract_program_mismatch_blocker`; it is a missing staged artifact under the read-only deps path that the current instructions also forbid me to author.

- Reference paths consulted during this round:
  `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  `QCP_examples/LLM_bench/Engineering/string/strlen.c`
  `tutorial/T8-function-call.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_22303810994_p124_valid_date/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_22303810994_p124_valid_date/logs/agent_last_message_20260616_223039.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
