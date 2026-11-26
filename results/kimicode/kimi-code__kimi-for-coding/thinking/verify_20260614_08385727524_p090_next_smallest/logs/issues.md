# Execution Issues

## Agent Protocol Violation

- Reason: `agent_modified_staged_deps_specs`
- Audit detail: `staged bare spec dep modified: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260614_08385727524_p090_next_smallest/deps/p090_next_smallest.v differs from /home/yangfp/CAV/C/CAV/input/humaneval/p090_next_smallest.v`
- Final result detail: `staged_deps_specs_changed`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_08385727524_p090_next_smallest/logs/agent_last_message_20260614_083857.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `generated_helper_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260614_08385727524_p090_next_smallest/coq/generated/debug_proof.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_08385727524_p090_next_smallest/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_08385727524_p090_next_smallest/logs/agent_last_message_20260614_083857.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
