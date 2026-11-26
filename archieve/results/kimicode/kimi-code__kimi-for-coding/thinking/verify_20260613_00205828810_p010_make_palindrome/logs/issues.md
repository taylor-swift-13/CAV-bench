# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260613_00205828810_p010_make_palindrome/deps/p010_make_palindrome.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p010_make_palindrome.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_00205828810_p010_make_palindrome/logs/agent_last_message_20260613_002058.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `75`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260613_00205828810_p010_make_palindrome/logs/agent_stderr_20260613_002058.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260613_00205828810_p010_make_palindrome/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260613_00205828810_p010_make_palindrome/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_00205828810_p010_make_palindrome/logs/agent_last_message_20260613_002058.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
