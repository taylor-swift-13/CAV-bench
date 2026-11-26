# Issues

1. Symexec parser blocker on the staged QCP C file

- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_062409953_p071_triangle_area/p071_triangle_area_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_062409953_p071_triangle_area/p071_triangle_area_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_062409953_p071_triangle_area/p071_triangle_area_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_062409953_p071_triangle_area -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_062409953_p071_triangle_area/verify_20260713_062409953_p071_triangle_area.c --no-exec-info`
- Cwd:
  `/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming`
- Error:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_062409953_p071_triangle_area/verify_20260713_062409953_p071_triangle_area.c:1:9`
- Failing source:
  [verify_20260713_062409953_p071_triangle_area.c](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260713_062409953_p071_triangle_area/verify_20260713_062409953_p071_triangle_area.c:1)
- Observation:
  The staged file starts with standard-library angle-bracket includes like `#include <stdbool.h>`.
  The current symexec parser rejects that token shape at line 1 before any VC generation.

2. Audit boundary prevents source-side workaround

- Runner audit script:
  [run_audit.sh](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260713_062409953_p071_triangle_area/run_audit.sh:20)
- Relevant audit rule:
  It checks that the stripped executable token stream of the QCP C file remains exactly
  `#include <stdbool.h> #include <stddef.h> #include <stdlib.h> #include <math.h> #include <string.h> #include <stdio.h> #include "verification_stdlib.h" #include "verification_list.h" double he_external_pow(double x, double y);`
- Impact:
  Any edit that would convert angle-bracket includes into the quoted include form expected by symexec would change the audited executable token stream and fail runner audit.

3. No downstream proof work is reachable

- Because symexec fails before generating:
  `p071_triangle_area_goal.v`, `p071_triangle_area_proof_auto.v`, `p071_triangle_area_proof_manual.v`, `p071_triangle_area_goal_check.v`
- There is no valid generated manual VC to prove, and final dependency-ordered coqc cannot start.

4. Files and references read for this attempt

- Repo skill:
  `../skills/verify/SKILL.md`
- QCP skills:
  `.agents/skills/verification-orchestrator/SKILL.md`
  `.agents/skills/annotation-filling/SKILL.md`
  `.agents/skills/annotation-checking/SKILL.md`
  `.agents/skills/vc-checking/SKILL.md`
  `.agents/skills/group-worker-proving/SKILL.md`
  `.agents/skills/final-check/SKILL.md`
- QCP docs:
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/annotation-filling/docs/annotation-guide.md`
  `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
  `.agents/skills/annotation-filling/docs/array-string-guide.md`
  `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/final-check/docs/final-check-guide.md`
- Example scan used for this failure:
  `QCP_examples/LLM_bench/...` and `QCP_examples/QCP_demos_LLM/...` include patterns, confirming the repo normally uses quoted verification headers rather than angle-bracket libc headers for symexec-facing cases.

5. Blocker classification

- This is not a `contract_program_mismatch_blocker`.
- It is an input/parser compatibility blocker in the staged case artifact combined with a runner audit rule that forbids the only obvious source-level repair.

Final Result: Fail
