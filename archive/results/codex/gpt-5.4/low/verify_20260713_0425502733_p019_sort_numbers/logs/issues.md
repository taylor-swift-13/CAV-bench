# Issues

## Symexec parser blocker at staged source header

- Time: 2026-07-13 04:27:30 +0800
- Command:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0425502733_p019_sort_numbers/p019_sort_numbers_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0425502733_p019_sort_numbers/p019_sort_numbers_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0425502733_p019_sort_numbers/p019_sort_numbers_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0425502733_p019_sort_numbers -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0425502733_p019_sort_numbers/verify_20260713_0425502733_p019_sort_numbers.c --no-exec-info
```

- CWD: `/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming`
- Observed error:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0425502733_p019_sort_numbers/verify_20260713_0425502733_p019_sort_numbers.c:1:9
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_0425502733_p019_sort_numbers/verify_20260713_0425502733_p019_sort_numbers.c
```

- Source lines 1-8:

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdio.h>
#include "verification_stdlib.h"
#include "verification_list.h"
```

- Diagnosis:
  The fixed QCP parser for this run expects `#include` to use a string literal token, but the staged case begins with angle-bracket includes. The parser fails before any annotation, symexec, VC generation, or proof work can start.

- Why this is not repairable inside the allowed workflow:
  The runner-side audit script for this case enforces the exact stripped executable token stream of the current C file, including the six `#include <...>` directives at lines 1-6. Rewriting them to `#include "..."` would change the executable token stream and fail the source-integrity audit, so the parser issue cannot be fixed by an allowed annotation-only edit.

- Contract status:
  No contract/program semantic mismatch was reached. The blocker occurs before symbolic execution and before any VC exists.

- Official references read for this attempt:
  `../skills/verify/SKILL.md`
  `.agents/skills/verification-orchestrator/SKILL.md`
  `.agents/skills/annotation-filling/SKILL.md`
  `.agents/skills/annotation-checking/SKILL.md`
  `.agents/skills/vc-checking/SKILL.md`
  `.agents/skills/group-worker-proving/SKILL.md`
  `.agents/skills/final-check/SKILL.md`
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/annotation-filling/docs/annotation-guide.md`
  `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
  `.agents/skills/annotation-filling/docs/array-string-guide.md`
  `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
  `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/group-worker-proving/docs/reference-cases.md`
  `.agents/skills/final-check/docs/final-check-guide.md`

- Official example references inspected:
  `QCP_examples/LLM_bench/Algorithms/discretize/discretize.c`
  `QCP_examples/CAV/verify_20260713_0425502733_p019_sort_numbers/string.h`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0425502733_p019_sort_numbers/logs/leakage_audit.json:categories=cav_parent_scan`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0425502733_p019_sort_numbers/logs/agent_last_message_20260713_042550.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
