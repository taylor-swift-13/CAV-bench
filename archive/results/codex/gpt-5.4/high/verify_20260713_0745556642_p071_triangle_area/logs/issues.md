contract_program_mismatch_blocker

Case:
- Target function from runner prompt: `p071_triangle_area`
- Active C file: `QCP_examples/CAV/verify_20260713_0745556642_p071_triangle_area/verify_20260713_0745556642_p071_triangle_area.c`
- Active deps spec: `SeparationLogic/examples/CAV/verify_20260713_0745556642_p071_triangle_area/deps/p071_triangle_area.v`

Observed source mismatch:
- The active C file is only 13 lines long.
- It contains one external declaration, `double he_external_pow(double x, double y)`, with contract `Require emp Ensure he_pow_spec(x, y, __return)`.
- It contains no definition or declaration named `p071_triangle_area`.
- `rg -n "p071_triangle_area|he_external_pow"` over the active C/spec paths only finds `he_external_pow` in the active C file.

Tooling failure on untouched staged source:
- Exact runner symexec command was executed from `QualifiedCProgramming/`.
- Symexec failed before any verification VC generation with:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0745556642_p071_triangle_area/verify_20260713_0745556642_p071_triangle_area.c:1:9`
- The failing token is the first angle-bracket include, `#include <stdbool.h>`.

Why this cannot be repaired by annotation/proof:
- Runner audit freezes the executable C after stripping comments/annotations. Its expected executable token stream includes the angle-bracket standard includes and only the `he_external_pow` declaration.
- QCP official examples in scope use quoted verification includes such as `#include "verification_stdlib.h"` and `#include "verification_list.h"`. The staged source is outside that accepted symexec pattern at line 1.
- Changing angle-bracket includes or adding the missing `p071_triangle_area` function would change the executable program and fail the runner audit.
- Leaving the executable untouched makes the exact required symexec command fail before any annotation, generated VC, or manual proof work can start.

Conclusion:
- This case must return to Contract/runner staging for correction.
- The runner target/function contract (`p071_triangle_area`) does not match the staged executable program, which only exposes `he_external_pow`.
- The staged executable form is also not parseable by the required QCP symexec command under the audit freeze, so no compliant annotation/proof repair path exists inside the allowed workspace boundary.

Reference reads used:
- `../skills/verify/SKILL.md`
- `QualifiedCProgramming/.agents/skills/verification-orchestrator/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-checking/SKILL.md`
- `QualifiedCProgramming/.agents/skills/vc-checking/SKILL.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/SKILL.md`
- `QualifiedCProgramming/.agents/skills/final-check/SKILL.md`
- `QualifiedCProgramming/.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/annotation-guide.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `QualifiedCProgramming/.agents/skills/annotation-filling/docs/array-string-guide.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/reference-cases.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/final-check/docs/final-check-guide.md`
- Example contrast: `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c`

Final Result: Fail
