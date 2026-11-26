# Issues

## 2026-07-06 proof-stage blocker

- Scope: proof-only run for `p125_split_words`
- Symexec command: ran once from `QualifiedCProgramming/` and completed successfully.
- First proof-stage compile gate attempted:

```text
cd SeparationLogic && coqc -Q examples/CAV/proof_20260706_20540732182_p125_split_words/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R stdlib SimpleC.StdLib -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260706_20540732182_p125_split_words/p125_split_words_goal.v
```

- Observed error:

```text
File "./examples/CAV/proof_20260706_20540732182_p125_split_words/p125_split_words_goal.v", line 20, characters 15-24:
Error: Cannot find a physical path bound to logical path coins_125.
```

- Diagnosis:
  - The staged annotated C contains `/*@ Import Coq Require Import coins_125 */`.
  - Symexec propagated that import into generated `p125_split_words_goal.v`, `p125_split_words_proof_auto.v`, and `p125_split_words_proof_manual.v`.
  - No `coins_125.v` exists in the active case workspace, its `deps/`, or elsewhere in the repo snapshot searched during this run.
  - Because `goal.v` does not compile, the proof stage cannot reach manual VC proving or the required final-check compile sequence.

- Search evidence:
  - Searched for `coins_125`, `coins_*.v`, and the referenced spec symbols such as `problem_125_pre_z`, `split_scan_state_125`, and `odd_lower_count_125`.
  - Hits only appear in the staged C and the symexec-generated case files; no provider file for module `coins_125` is present.

- Relevant references read during this run:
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
  - `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/final-check/docs/use-notes.md`
  - `.agents/skills/final-check/docs/symexec-refresh.md`
  - `.agents/skills/final-check/docs/coq-compilation.md`
  - `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
  - `.agents/skills/verification-orchestrator/docs/forbidden_lemma.md`

- Blocking reason:
  - This is a missing case-local Coq dependency / formal library artifact, not a confirmed `contract_program_mismatch_blocker`.
  - Under the runner constraints for this turn, only `p125_split_words_proof_manual.v` and these log files may be edited after symexec, so the missing imported module cannot be supplied here.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_20540732182_p125_split_words/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_20540732182_p125_split_words/logs/agent_last_message_20260706_205407.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
