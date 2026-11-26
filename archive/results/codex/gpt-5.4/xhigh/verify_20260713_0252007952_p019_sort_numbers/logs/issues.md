# Issues

## Scope and references read

- Repo verify skill: `../skills/verify/SKILL.md`
- QCP skills: `QualifiedCProgramming/.agents/skills/{verification-orchestrator,annotation-filling,annotation-checking,vc-checking,group-worker-proving,final-check}/SKILL.md`
- QCP docs: annotation-checking `docs/spec-quality-checklist.md`; annotation-filling `docs/{annotation-guide,pure-proposition-predicates,array-string-guide}.md`; group-worker-proving `docs/{reference-cases,pure-proposition-proof-patterns,coq-tooling-policy,refinement-proof-tactics,separation-logic-whole-proof-tactics}.md`; final-check `docs/final-check-guide.md`
- Related official examples consulted before attempting edits:
  - `QCP_examples/QCP_demos_LLM/sortArray.c`
  - `QCP_examples/LLM_bench/Algorithms/quicksort/int_array_quicksort.c`

## Blocking issue

1. The active QCP C mirror file `QCP_examples/CAV/verify_20260713_0252007952_p019_sort_numbers/verify_20260713_0252007952_p019_sort_numbers.c` is only 18 lines long and contains no `p019_sort_numbers` definition.
2. The file begins with system-header includes that the required QCP `symexec` command does not accept:

```text
1  #include <stdbool.h>
2  #include <stddef.h>
3  #include <stdlib.h>
4  #include <math.h>
5  #include <string.h>
6  #include <stdio.h>
...
10 int strlen(char *s)
11 /*@ With l n
...
18 */;
```

3. The first required symexec run failed before any annotation/proof work could begin:

```text
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0252007952_p019_sort_numbers/p019_sort_numbers_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0252007952_p019_sort_numbers/p019_sort_numbers_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0252007952_p019_sort_numbers/p019_sort_numbers_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0252007952_p019_sort_numbers -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0252007952_p019_sort_numbers/verify_20260713_0252007952_p019_sort_numbers.c --no-exec-info
```

Error:

```text
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_0252007952_p019_sort_numbers/verify_20260713_0252007952_p019_sort_numbers.c
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0252007952_p019_sort_numbers/verify_20260713_0252007952_p019_sort_numbers.c:1:9
```

4. Before the first symexec attempt, the active Coq mirror had no generated target files; only `deps/p019_sort_numbers.v` existed, and it contained only imports. The failed symexec run then created four zero-length placeholders:
   - `p019_sort_numbers_goal.v`
   - `p019_sort_numbers_proof_auto.v`
   - `p019_sort_numbers_proof_manual.v`
   - `p019_sort_numbers_goal_check.v`
5. `SeparationLogic/examples/CAV/verify_20260713_0252007952_p019_sort_numbers/run_audit.sh` hard-codes a source-integrity check requiring the executable C, after stripping comments/annotations, to remain exactly this current 18-line file. That means:
   - removing the unsupported `<...>` system includes would violate source integrity;
   - adding a missing `p019_sort_numbers` executable definition would also violate source integrity.

## Why this could not be repaired inside annotation/proof

- This is not an annotation weakness, missing invariant, missing helper lemma, or manual VC proof gap.
- The required symexec entrypoint fails at parsing the staged executable file before any VC is generated.
- The staged executable file also does not contain the target function named in the case prompt.
- Because source integrity forbids modifying the executable C beyond annotations/comments, there is no compliant in-workspace edit that can both preserve the audited executable and make the required symexec parseable.

## Conclusion

Current blocker classification: `non_contract_input_artifact_blocker`.

This is not recorded as `contract_program_mismatch_blocker`, because the failure is caused by the staged active source artifact and target mismatch, not by a semantic conflict between the contract and an existing original program body.
