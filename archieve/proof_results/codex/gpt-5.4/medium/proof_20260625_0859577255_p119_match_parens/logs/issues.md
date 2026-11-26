## Issue 1: final-check blocked before manual proof compilation

- phase: final-check compile gate
- status: blocked
- command:
  `cd SeparationLogic && coqc -Q examples/CAV/proof_20260625_0859577255_p119_match_parens/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260625_0859577255_p119_match_parens/p119_match_parens_goal.v`
- result:
  `File "./examples/CAV/proof_20260625_0859577255_p119_match_parens/p119_match_parens_goal.v", line 36, characters 11-22:
  Error: The reference ascii_range was not found in the current environment.`
- reproduction:
  1. `symexec` succeeded once and generated `p119_match_parens_goal.v`, `p119_match_parens_proof_auto.v`, `p119_match_parens_proof_manual.v`, `p119_match_parens_goal_check.v`.
  2. `deps/string_bridge.v` compiled successfully.
  3. `deps/p119_match_parens.v` compiled successfully.
  4. The first compile of generated `p119_match_parens_goal.v` failed with the error above.
- diagnosis:
  - generated [p119_match_parens_goal.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/proof_20260625_0859577255_p119_match_parens/p119_match_parens_goal.v:18) imports `p119_match_parens` but does not import `string_bridge`.
  - deps [p119_match_parens.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/proof_20260625_0859577255_p119_match_parens/deps/p119_match_parens.v:64) uses `Require Import string_bridge.`, which does not re-export `ascii_range` to downstream files.
  - the generated goal directly mentions `ascii_range` starting at [p119_match_parens_goal.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/proof_20260625_0859577255_p119_match_parens/p119_match_parens_goal.v:36), so the runner compile sequence fails before `proof_manual.v` can be validated.
- scope impact:
  - blocks `goal.v`
  - blocks `proof_auto.v`
  - blocks `proof_manual.v`
  - blocks `goal_check.v`
- constraint:
  - user write scope after symexec is limited to `p119_match_parens_proof_manual.v` and `logs/issues.md` / `logs/metrics.md`.
  - fixing this blocker would require changing generated `p119_match_parens_goal.v` or the dependency export surface in `deps/`, both disallowed by the task constraints.
- conclusion:
  - this is not a `contract_program_mismatch_blocker`.
  - runner acceptance cannot be reached within the allowed write surface because final-check stops at generated `goal.v`.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260625_0859577255_p119_match_parens/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260625_0859577255_p119_match_parens/logs/agent_last_message_20260625_085957.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
