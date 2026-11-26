# Issues

## 2026-06-24 proof-stage blocker

- Mode: `run-proof`
- Symexec: succeeded once on `QCP_examples/CAV/proof_20260624_20444029987_p086_anti_shuffle/proof_20260624_20444029987_p086_anti_shuffle.c`
- First compile blocker:
  - Command: `cd SeparationLogic && coqc -Q examples/CAV/proof_20260624_20444029987_p086_anti_shuffle/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260624_20444029987_p086_anti_shuffle/p086_anti_shuffle_goal.v`
  - Error:
    - `File "./examples/CAV/proof_20260624_20444029987_p086_anti_shuffle/p086_anti_shuffle_goal.v", line 34, characters 11-22:`
    - `Error: The reference ascii_range was not found in the current environment.`
- Root cause:
  - The staged C and generated `p086_anti_shuffle_goal.v` reference `ascii_range`.
  - `SeparationLogic/examples/CAV/proof_20260624_20444029987_p086_anti_shuffle/deps/string_bridge.v` defines `ascii_range`.
  - `SeparationLogic/examples/CAV/proof_20260624_20444029987_p086_anti_shuffle/deps/p086_anti_shuffle.v` does `Require Import string_bridge`, but it does not re-export `ascii_range`, and the generated `p086_anti_shuffle_goal.v` only imports `p086_anti_shuffle`, not `string_bridge`.
  - `coqtop` confirmation:
    - `Require Import p086_anti_shuffle.`
    - `Check ascii_range.` fails.
    - `Check anti_shuffle_output.` succeeds.
- Impact:
  - `p086_anti_shuffle_goal.v` does not compile.
  - Therefore `p086_anti_shuffle_proof_auto.v`, `p086_anti_shuffle_proof_manual.v`, and `p086_anti_shuffle_goal_check.v` cannot enter final-check.
  - This is a staged deps/goal integration blocker, not a confirmed `contract_program_mismatch_blocker`.
- Read references used for this run:
  - `../skills/verify/SKILL.md`
  - `.agents/skills/verification-orchestrator/SKILL.md`
  - `.agents/skills/annotation-filling/SKILL.md`
  - `.agents/skills/annotation-checking/SKILL.md`
  - `.agents/skills/vc-checking/SKILL.md`
  - `.agents/skills/vc-proving/SKILL.md`
  - `.agents/skills/final-check/SKILL.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/vc-proving/docs/use-notes.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/vc-proving/docs/reference-cases.md`
  - `.agents/skills/final-check/docs/use-notes.md`
  - `.agents/skills/final-check/docs/symexec-refresh.md`
  - `.agents/skills/final-check/docs/coq-compilation.md`
  - `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260624_20444029987_p086_anti_shuffle/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260624_20444029987_p086_anti_shuffle/logs/agent_last_message_20260624_204440.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
