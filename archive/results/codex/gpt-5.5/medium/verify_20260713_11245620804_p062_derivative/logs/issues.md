# Issues

## Environment/staging blocker

- Required repo-level CAV verify skill was read from `../skills/verify/SKILL.md`.
- Required QCP official skill docs requested under `.agents/skills/` were not present in this mirror. The `.agents` directory exists but contains no files.
- The exact runner-provided symexec command was attempted from the QCP root and failed before annotation checking:

```text
/bin/bash: line 1: linux-binary/symexec: No such file or directory
```

- The active Coq directory contains only `deps/p062_derivative.v` and `run_audit.sh`; generated `p062_derivative_goal.v`, `p062_derivative_proof_auto.v`, `p062_derivative_proof_manual.v`, and `p062_derivative_goal_check.v` are absent.
- `coqc -v` reports Coq 8.20.1, and the staged bare dep `deps/p062_derivative.v` compiles, but the final-check load paths warn that the staged mirror lacks the normal QCP library directories such as `flocq/src`, `SeparationLogic`, `unifysl`, `sets`, and `stdlib`.

## Resolution status

No annotation or proof edit was made. Producing target `.v` files manually would violate the QCP workflow rule that `goal.v`, `proof_auto.v`, and `goal_check.v` are generated only by symexec, and the missing `symexec` binary prevents the required annotation/symexec/proof/final-check loop from running in this workspace.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_11245620804_p062_derivative/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_11245620804_p062_derivative/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_11245620804_p062_derivative/logs/agent_last_message_20260713_112456.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
