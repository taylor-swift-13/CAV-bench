## Issues

1. First formal `symexec` failed at the second `for` loop with:
   `cannot find the program variable j(341) in assertion`
   File: `QCP_examples/CAV/verify_20260703_18000218937_p040_triples_sum_to_zero/verify_20260703_18000218937_p040_triples_sum_to_zero.c`
   Cause: nested-loop boundary assertions tracked `i/j/k` progress predicates but did not preserve live local ownership for `j`/`k` before loop-header initialization.
   Fix: re-entered annotation, added `has_permission(&j)` / `has_permission(&k)` only at the boundaries where those locals were live but not value-tracked, then reran `symexec` successfully to file end.

2. `proof_manual.v` stayed empty after `symexec`.
   Cause: QCP does not overwrite an existing manual file; the first failed run had already created an empty file.
   Fix: backed up the first generated artifacts under `.tmp/backup_after_first_symexec/`, regenerated `goal/proof_auto/goal_check`, then filled the manual burden explicitly.

3. `vc-checking` found 10 manual obligations:
   `safety_wit_6`, `safety_wit_7`, `entail_wit_1`, `entail_wit_3`, `entail_wit_5`, `entail_wit_7`, `entail_wit_8`, `entail_wit_10`, `entail_wit_12`, `entail_wit_14`.
   Triage result: 9 directly proofable, 1 pure proof-structure case (`entail_wit_14`) needing only a proof-local ordering argument; no annotation rollback and no lib change.

4. `vc-proving` completed without any case-local lib/helper migration.
   The final formal manual contains only the 10 real manual witness proofs and no top-level helper lemma, `Definition`, `Fixpoint`, `Inductive`, `Notation`, `Axiom`, or `Admitted`.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/verification-orchestrator/docs/use-notes.md`
- `.agents/skills/verification-orchestrator/docs/phase-ownership.md`
- `.agents/skills/verification-orchestrator/docs/state-machine.md`
- `.agents/skills/verification-orchestrator/docs/artifact-templates.md`
- `.agents/skills/verification-orchestrator/docs/delegation-contracts.md`
- `.agents/skills/verification-orchestrator/docs/invalidation-rules.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-filling/docs/use-notes.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
- `.agents/skills/annotation-filling/docs/array-predicate-selection.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/vc-proving/docs/use-notes.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/final-check/docs/use-notes.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c`
- `SeparationLogic/examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray_lib.v`
- `SeparationLogic/examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/dll_auto.c`
- `QCP_examples/QCP_demos_LLM/sll_auto.c`
- `QCP_examples/QCP_demos_LLM/sum.c`

Final Result: Success
