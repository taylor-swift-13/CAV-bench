# Issues

1. Parser/front-end blocker on original staged C.
   - Command: `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_05361130489_p047_median/p047_median_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_05361130489_p047_median/p047_median_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_05361130489_p047_median/p047_median_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_05361130489_p047_median -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_05361130489_p047_median/verify_20260713_05361130489_p047_median.c --no-exec-info`
   - Error on original staged file: `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT ...:1:9`
   - Cause: the staged case uses system includes with `<...>`, which QCP did not accept in this mirror.

2. External-library spec blocker after reducing the parser issue.
   - Diagnostic-only temporary edit showed QCP can parse `float` and the target function body.
   - Next failure: `fatal error: Cannot find the function spec name anonymous for function qsort ...:22:4`
   - Cause: within the allowed official QCP read scope, there is no available `qsort` spec or function-pointer-comparator reference case.

3. Memory-model blocker even with a temporary weak `qsort` stub spec.
   - Next failure: `fatal error: Cannot derive the precondition of Memory Read. ...:27:21`
   - This occurred at the first `l[...]` read after `qsort`.
   - Cause: within the allowed official QCP read scope, no `FloatArray`/`DoubleArray` resource predicate or float-array verification example exists, so the case cannot establish the required memory-read resource in the standard workflow.

4. Read scope used for diagnosis.
   - Repo skill: `../skills/verify/SKILL.md`
   - QCP skills:
     - `.agents/skills/verification-orchestrator/SKILL.md`
     - `.agents/skills/annotation-filling/SKILL.md`
     - `.agents/skills/annotation-checking/SKILL.md`
     - `.agents/skills/vc-checking/SKILL.md`
     - `.agents/skills/group-worker-proving/SKILL.md`
     - `.agents/skills/final-check/SKILL.md`
   - QCP docs:
     - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
     - `.agents/skills/annotation-filling/docs/annotation-guide.md`
     - `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
     - `.agents/skills/annotation-filling/docs/array-string-guide.md`
     - `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
     - `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
     - `.agents/skills/final-check/docs/final-check-guide.md`
   - Official examples/docs actually inspected for matching patterns:
     - `QCP_examples/QCP_demos_LLM/sortArray.c`
     - `QCP_examples/QCP_demos_LLM/bubble_sort.c`
     - `QCP_examples/stdlib/string.h`
     - `QCP_examples/QCP_demos_LLM/verification_stdlib.h`
     - `QCP_examples/QCP_demos_LLM/verification_list.h`

5. Blocker classification.
   - `contract_program_mismatch_blocker`
   - The program semantics depend on external `qsort` over `float*` plus subsequent verified reads from the reordered float array.
   - In the current official QCP mirror and allowed read scope, there is no available verified path to express or discharge that behavior: no `qsort` spec, no comparator-function-pointer workflow example, and no float-array memory predicate/example.
   - This cannot be repaired by local annotation/proof edits alone without introducing unsupported or untrusted semantics.

Final Result: Fail
