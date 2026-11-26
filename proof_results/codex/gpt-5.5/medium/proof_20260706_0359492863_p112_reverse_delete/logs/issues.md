# Issues

## dependency_staging_blocker

- Status: blocked before manual proof compilation.
- Symexec: succeeded exactly once from `QualifiedCProgramming` and generated `p112_reverse_delete_goal.v`, `p112_reverse_delete_proof_auto.v`, `p112_reverse_delete_proof_manual.v`, and `p112_reverse_delete_goal_check.v`.
- First failing gate: baseline Coq compile of generated `p112_reverse_delete_goal.v`.
- Error:
  ```text
  File "./examples/CAV/proof_20260706_0359492863_p112_reverse_delete/p112_reverse_delete_goal.v", line 20, characters 15-24:
  Error: Cannot find a physical path bound to logical path coins_112.
  ```
- Cause: the annotated C contains `/*@ Import Coq Require Import coins_112 */`, and symexec propagated `Require Import coins_112.` into the generated goal, proof_auto, and proof_manual files. The active Coq dependency directory only contains `deps/p112_reverse_delete.v`; no `coins_112.v` is present in the active case workspace or approved shared paths.
- Constraints preventing local repair: the run-proof prompt allows edits only to `p112_reverse_delete_proof_manual.v`, `logs/issues.md`, and `logs/metrics.md` after symexec. It explicitly forbids editing generated files, `deps/`, or the annotated C. Creating or renaming the missing dependency would violate those boundaries.
- Proof impact: no manual proof obligation can be typechecked until the missing `coins_112` dependency is staged or the generated import source is corrected upstream.
- This is not classified as `contract_program_mismatch_blocker`: the observed failure is a missing Coq dependency/module binding before any contract/program semantic proof obligation is reached.

## References Read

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
- `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/vc-proving/docs/refinement-vc-tutorial/safeExec_proof_tutorial.md`
- `.agents/skills/vc-proving/docs/refinement-vc-tutorial/refinement_proof_tutorial.md`
- `.agents/skills/vc-proving/docs/refinement-vc-tutorial/spatial_proof_tutorial.md`
- `.agents/skills/final-check/docs/use-notes.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `.agents/skills/verification-orchestrator/docs/forbidden_lemma.md`

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_0359492863_p112_reverse_delete/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_0359492863_p112_reverse_delete/logs/agent_last_message_20260706_035949.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
