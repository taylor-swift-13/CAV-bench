# Issues

- `symexec` fails before goal generation at `QCP_examples/CAV/verify_20260609_14284931489_p086_anti_shuffle/verify_20260609_14284931489_p086_anti_shuffle.c:103`.
- Current fatal error:
  - `Cannot find the with variable for n in spec (null)`
- I tried the following annotation variants on the `strlen(s)` call:
  - plain `where l = l, n = len`
  - `where (strlen) ...` with multiple binding-name variants
  - spec-label experiments on the local `strlen` contract
  - a single-variable `strlen` contract using `Zlength(l)` directly
- None of the variants produced a successful `symexec` run.
- The generated files in the active Coq directory remained empty after failed runs.
- I restored the C source to the standard string-case pattern:
  - `string_bridge` import present
  - local `strlen` declaration present
  - `p086_anti_shuffle` uses `strlen(s)` and the standard `CharArray::full` contract pattern

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_14284931489_p086_anti_shuffle/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_14284931489_p086_anti_shuffle/logs/agent_last_message_20260609_142849.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
