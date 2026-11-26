# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260616_20081422949_p067_fruit_distribution/deps/p067_fruit_distribution.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p067_fruit_distribution.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_20081422949_p067_fruit_distribution/logs/agent_last_message_20260616_200814.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_20081422949_p067_fruit_distribution/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260616_20081422949_p067_fruit_distribution/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_20081422949_p067_fruit_distribution/logs/agent_last_message_20260616_200814.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
