## Issue 1: final-check compile is blocked before manual proving

- Date: 2026-07-06
- Stage: `goal.v` compile during the required QCP final-check sequence
- Symptom:
  - `coqc` for `examples/CAV/proof_20260706_19021831745_p031_is_prime/p031_is_prime_goal.v` fails immediately.
- Confirmed command:
```bash
cd SeparationLogic && coqc -Q examples/CAV/proof_20260706_19021831745_p031_is_prime/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R stdlib SimpleC.StdLib -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260706_19021831745_p031_is_prime/p031_is_prime_goal.v
```
- Error:
```text
File "./examples/CAV/proof_20260706_19021831745_p031_is_prime/p031_is_prime_goal.v", line 19, characters 15-23:
Error: Cannot find a physical path bound to logical path coins_31.
```
- Root cause:
  - The generated files `p031_is_prime_goal.v`, `p031_is_prime_proof_auto.v`, and `p031_is_prime_proof_manual.v` all contain `Require Import coins_31.`
  - The active staged dependency directory `SeparationLogic/examples/CAV/proof_20260706_19021831745_p031_is_prime/deps/` only contains `p031_is_prime.v`.
  - No `coins_31.v` or `coins_31.vo` exists in the active case workspace, so the required compile path cannot be resolved.
- Why this blocks proof work:
  - `goal.v` cannot compile, so `proof_auto.v`, `proof_manual.v`, and `goal_check.v` cannot enter the required compile chain.
  - Under the requested write restriction after symexec, I did not create any extra compatibility file in `deps/` or elsewhere.
- Files checked:
  - `SeparationLogic/examples/CAV/proof_20260706_19021831745_p031_is_prime/p031_is_prime_goal.v`
  - `SeparationLogic/examples/CAV/proof_20260706_19021831745_p031_is_prime/p031_is_prime_proof_auto.v`
  - `SeparationLogic/examples/CAV/proof_20260706_19021831745_p031_is_prime/p031_is_prime_proof_manual.v`
  - `SeparationLogic/examples/CAV/proof_20260706_19021831745_p031_is_prime/deps/p031_is_prime.v`
- Resolution status:
  - Blocked on staged spec/dependency packaging mismatch (`coins_31` import target missing from active case workspace).

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_19021831745_p031_is_prime/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_19021831745_p031_is_prime/logs/agent_last_message_20260706_190218.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
