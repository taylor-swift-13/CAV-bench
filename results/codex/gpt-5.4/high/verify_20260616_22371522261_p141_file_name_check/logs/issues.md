## Issues

- Initial symexec failure at `verify_20260616_22371522261_p141_file_name_check.c:62`:
  `Cannot derive the precondition of function strlen`.
  Fixed by adding the explicit call-site instantiation
  `strlen(file_name) /*@ where l = l, n = len */`
  following the official `QCP_examples/QCP_demos_LLM/kmp_rel.c` pattern.

- Second symexec failure at loop entry:
  `Error: Lack of assertions in some paths for the loop!`
  Fixed by adding a loop `Inv Assert` that tracks:
  `0 <= i <= n`, prefix counts via `digit_count_upto(i, l)` and
  `dot_count_upto(i, l)`, simple bounds for `numdigit`/`numdot`, and the
  preserved string resource.

- Third symexec failure at function end:
  `Fail to Remove Memory Permission of c3`.
  Fixed by strengthening the loop invariant with live-local bridges:
  `w == Znth(0, l, 0)` and
  `c0/c1/c2/c3 == Znth(n-4/n-3/n-2/n-1, l, 0)`,
  plus `5 <= n`.

- Current blocker is external staging, not contract/program mismatch:
  `bash SeparationLogic/examples/CAV/verify_20260616_22371522261_p141_file_name_check/run_audit.sh`
  now passes source-integrity and symexec, but fails at the first compile step
  because the active mirror is missing
  `SeparationLogic/examples/CAV/verify_20260616_22371522261_p141_file_name_check/deps/`.
  Exact audit log excerpt:
  `Cannot open examples/CAV/verify_20260616_22371522261_p141_file_name_check/deps`
  and
  `Can't find file ./examples/CAV/verify_20260616_22371522261_p141_file_name_check/deps/string_bridge.v`.
  The runner prompt marks this deps directory as staged read-only input, so I did
  not create or modify it.

- Manual-proof status:
  `p141_file_name_check_proof_manual.v` remains empty after symexec, so there are
  no hand-written obligations currently staged in the manual file. The case is
  blocked before proof/final-check by the missing read-only deps input.

- Reference examples used:
  `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  `QCP_examples/LLM_bench/Engineering/string/strlen.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_22371522261_p141_file_name_check/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_22371522261_p141_file_name_check/logs/agent_last_message_20260616_223715.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
