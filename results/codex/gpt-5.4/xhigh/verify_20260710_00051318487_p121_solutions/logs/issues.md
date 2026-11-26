# issues.md

## Resolved Issues

1. Missing loop annotation in `verify_20260710_00051318487_p121_solutions.c`
   - Symptom: the staged C file had no loop invariant for the `for (i = 0; i * 2 < lst_size; i++)` traversal.
   - Resolution: added a predicate-first invariant stating:
     - pre-state bridge for `lst` / `lst_size`
     - preserved `IntArray::full`
     - `0 <= i <= lst_size`
     - `2 * i <= lst_size + 1`
     - `s == sum_odd_at_even_upto(i, lv)`

2. Generated manual VC set required 5 witness proofs
   - Witnesses:
     - `p121_solutions_safety_wit_10`
     - `p121_solutions_entail_wit_1`
     - `p121_solutions_entail_wit_2_1`
     - `p121_solutions_entail_wit_2_2`
     - `p121_solutions_return_wit_1`
   - Resolution:
     - arithmetic safety witness solved by instantiating `sum_odd_at_even_int_range`
     - loop-entry witness solved directly by `pre_process`
     - two loop-step witnesses solved by unfolding one step of `sum_odd_at_even_upto`
     - return witness solved with a local stabilization argument showing later steps are no-ops once `2 * i >= Zlength lv`

3. Scratch proving import-path mismatch
   - Symptom: scratch manual under `.tmp/` could not reuse bare `Require Import p121_solutions.`
   - Resolution: scratch proving used the qualified dep path
     `From SimpleC.EE.CAV.verify_20260710_00051318487_p121_solutions.deps Require Import p121_solutions.`
   - Final official manual keeps that qualified import and compiles in the official loadpath.

4. Cleanup limitation in `logs/.tmp`
   - Symptom: the execution environment kept recreating synthetic mount-target files under `logs/.tmp` and the directory stayed busy during cleanup.
   - Resolution: removed case `.aux` files and case-local proving `.tmp` content; only the environment-managed synthetic `logs/.tmp` mount remained busy during the session.

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_goal.v`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `tutorial/T3-assertion-and-invariant.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/coq-compilation.md`

Final Result: Success
