# Issues

## contract_program_mismatch_blocker

Failure gate: canonical QCP symbolic execution, before VC generation.

Command evidence:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_03081328583_p037_sort_even/p037_sort_even_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_03081328583_p037_sort_even/p037_sort_even_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_03081328583_p037_sort_even/p037_sort_even_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_03081328583_p037_sort_even -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_03081328583_p037_sort_even/verify_20260713_03081328583_p037_sort_even.c --no-exec-info
```

Return code: 1.

Key diagnostic:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_03081328583_p037_sort_even/verify_20260713_03081328583_p037_sort_even.c:1:9
```

The original executable source starts with system angle-bracket includes:

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdio.h>
```

The active case audit requires the executable token stream to remain unchanged after stripping comments/QCP annotations, and the expected function contract list is empty. Therefore the only edits allowed by the runner are comments/annotations. Comments cannot change QCP's parser input for line 1, so this failure cannot be repaired by C annotation, loop invariants, `case_lib`, manual proofs, or Coq helper lemmas.

I briefly tested a parser-compatibility direction by replacing the system includes with local verification includes and adding a `size_t` typedef. That allowed QCP to pass the include syntax but then failed on undeclared `malloc`; it also violated the source-integrity contract and was reverted. Official QCP examples consulted do not provide a raw `qsort` workflow or a `float*` array model that could preserve this program's executable semantics under the required unchanged token stream.

Generated target files were not produced successfully. Zero-length files left by the failed parser run were removed.

Relevant reference files read:

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/group-worker-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-guide.md`
- `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `.agents/skills/annotation-filling/docs/array-string-guide.md`
- `.agents/skills/group-worker-proving/docs/*.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/2DIntArray.c`
- `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`
- `QCP_examples/QCP_demos_LLM/int_array.strategies`
- `QCP_examples/Applications_human/convex_hull/convex_hull_def.h`
- `QCP_examples/Applications_human/convex_hull/point_array.strategies`

Final Result: Fail
