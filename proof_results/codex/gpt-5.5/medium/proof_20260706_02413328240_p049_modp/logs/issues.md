# Issues

## official_final_check_blocker: dependency_import_name_mismatch

- Symexec was run exactly once from `QualifiedCProgramming` and succeeded:
  - input C: `QCP_examples/CAV/proof_20260706_02413328240_p049_modp/proof_20260706_02413328240_p049_modp.c`
  - generated: `p049_modp_goal.v`, `p049_modp_proof_auto.v`, `p049_modp_proof_manual.v`, `p049_modp_goal_check.v`
- Manual proof obligations in `p049_modp_proof_manual.v` were filled with real proofs.
- Overlay validation for proof development succeeded after copying the staged spec source to a temporary module name matching the generated import:
  - temporary overlay: `/tmp/qcp_p049_modp_deps/coins_49.v`
  - checked: `p049_modp_proof_manual.v`
  - checked: `p049_modp_goal_check.v`
- Official final-check compile sequence fails before reaching `p049_modp_proof_manual.v`:

```text
File "./examples/CAV/proof_20260706_02413328240_p049_modp/p049_modp_goal.v", line 19, characters 15-23:
Error: Cannot find a physical path bound to logical path coins_49.
```

Root cause:

- The staged C contains `/*@ Import Coq Require Import coins_49 */`.
- Symexec generated `Require Import coins_49.` in `p049_modp_goal.v`.
- The active deps directory contains `deps/p049_modp.v`, not `deps/coins_49.v`.
- Coq rejects compiled-object aliasing because the source module name and target module name must coincide.

Resolution needed outside proof_manual scope:

- Provide the dependency under the logical module name `coins_49`, or change the staged C import to match `p049_modp`.
- Both changes are outside this run-proof write boundary because this task allowed writes only to `p049_modp_proof_manual.v` and logs after symexec.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_02413328240_p049_modp/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_02413328240_p049_modp/logs/agent_last_message_20260706_024134.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
