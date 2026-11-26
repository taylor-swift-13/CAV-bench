# Issues

## generated_goal_import_blocker

- scope: `SeparationLogic/examples/CAV/proof_20260623_20265427290_p038_decode_cyclic/p038_decode_cyclic_goal.v`
- phase: post-symexec compile / pre-manual-proof
- symptom:
  - sequential `coqc` stops at:
    - `File "./examples/CAV/proof_20260623_20265427290_p038_decode_cyclic/p038_decode_cyclic_goal.v", line 34, characters 11-22:`
    - `Error: The reference ascii_range was not found in the current environment.`
- root cause:
  - generated `p038_decode_cyclic_goal.v` uses `ascii_range` in witness definitions
  - `p038_decode_cyclic_goal.v` only does `Require Import p038_decode_cyclic.`
  - `deps/p038_decode_cyclic.v` itself does `Require Import string_bridge.`, but that does not re-export `ascii_range` into downstream files
  - therefore `goal.v` is not self-contained under the provided final-check compile command
- confirmation:
  - `symexec` ran exactly once and succeeded
  - `deps/string_bridge.v` compiles
  - direct Coq check reproduces the namespace issue:
    - `Require Import p038_decode_cyclic.`
    - `Check ascii_range.`
    - result: `Error: The reference ascii_range was not found in the current environment.`
- constraints:
  - per runner instructions, do not edit `goal.v`, `proof_auto.v`, `goal_check.v`, or files under `deps/`
  - because `goal.v` does not compile, `proof_manual.v` cannot be typechecked against the generated witnesses, and the final-check sequence cannot succeed
- impact:
  - this is not a `contract_program_mismatch_blocker`
  - this is a generated-artifact / import-surface blocker in the staged case

## commands_run

- symexec:
  - `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/proof_20260623_20265427290_p038_decode_cyclic/p038_decode_cyclic_goal.v --proof-auto-file=SeparationLogic/examples/CAV/proof_20260623_20265427290_p038_decode_cyclic/p038_decode_cyclic_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/proof_20260623_20265427290_p038_decode_cyclic/p038_decode_cyclic_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.proof_20260623_20265427290_p038_decode_cyclic -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/proof_20260623_20265427290_p038_decode_cyclic/proof_20260623_20265427290_p038_decode_cyclic.c --no-exec-info`
- compile attempts:
  - `deps/string_bridge.v`: passed
  - `deps/p038_decode_cyclic.v`: passed when run after `string_bridge.v`
  - `p038_decode_cyclic_goal.v`: blocked by missing `ascii_range`
- diagnostic reference check:
  - `printf "Require Import p038_decode_cyclic.\nCheck ascii_range.\n" | coqtop ...`
  - reproduced the same missing-reference error

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260623_20265427290_p038_decode_cyclic/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260623_20265427290_p038_decode_cyclic/logs/agent_last_message_20260623_202654.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
