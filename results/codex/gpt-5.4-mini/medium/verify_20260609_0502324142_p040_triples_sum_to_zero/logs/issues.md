# Issues

- `run_audit.sh` fails at `linux-binary/symexec` before any Coq artifact is generated.
- Current blocking error from `logs/agent_audit.log`:
  - `cannot find the program variable j(341) in assertion`
  - reported at `QCP_examples/CAV/verify_20260609_0502324142_p040_triples_sum_to_zero/verify_20260609_0502324142_p040_triples_sum_to_zero.c:50:8`
- I tried three annotation shapes without changing executable C:
  - loop invariants before the nested `for` loops
  - loop invariants inside the loop bodies, following existing QCP examples
  - temporary `Given j` / `Given k` hints, which QCP rejected with `Expected loop after loop invariant`
- The blocker appears to be QCP's handling of the middle `for (j = i + 1; ...)` loop when `j` is declared outside the loop header.
- Because the audit script requires the executable C to remain byte-for-byte identical after stripping comments, I did not rewrite the loop headers to `for (int j = ...)`, which would change the audited program text.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_0502324142_p040_triples_sum_to_zero/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_0502324142_p040_triples_sum_to_zero/logs/agent_last_message_20260609_054949.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
