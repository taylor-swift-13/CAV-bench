# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260621_13185920252_p086_anti_shuffle/deps/p086_anti_shuffle.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p086_anti_shuffle.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260621_13185920252_p086_anti_shuffle/logs/agent_last_message_20260621_131900.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260621_13185920252_p086_anti_shuffle/logs/agent_stderr_20260621_131900.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260621_13185920252_p086_anti_shuffle/logs/verify_audit.json:categories=executable_c_changed,forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260621_13185920252_p086_anti_shuffle/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260621_13185920252_p086_anti_shuffle/logs/agent_last_message_20260621_131900.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
