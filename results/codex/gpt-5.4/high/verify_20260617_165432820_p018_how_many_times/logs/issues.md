# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260617_165432820_p018_how_many_times/deps/p018_how_many_times.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p018_how_many_times.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260617_165432820_p018_how_many_times/logs/agent_last_message_20260617_165433.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260617_165432820_p018_how_many_times/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260617_165432820_p018_how_many_times/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260617_165432820_p018_how_many_times/logs/agent_last_message_20260617_165433.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
