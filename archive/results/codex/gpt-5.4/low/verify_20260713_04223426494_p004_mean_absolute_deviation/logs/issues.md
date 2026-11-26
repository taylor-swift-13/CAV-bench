# Issues

- Source-integrity vs QCP-parser blocker:
  `QCP_examples/CAV/verify_20260713_04223426494_p004_mean_absolute_deviation/verify_20260713_04223426494_p004_mean_absolute_deviation.c`
  must keep the original executable text, and the case-local audit script enforces that exact stripped executable form, including:
  `#include <stdbool.h>`, `#include <stddef.h>`, `#include <stdlib.h>`, `#include <math.h>`, `#include <string.h>`, `#include <stdio.h>`.

- Symexec failure with the original executable source:
  command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_04223426494_p004_mean_absolute_deviation/p004_mean_absolute_deviation_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_04223426494_p004_mean_absolute_deviation/p004_mean_absolute_deviation_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_04223426494_p004_mean_absolute_deviation/p004_mean_absolute_deviation_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_04223426494_p004_mean_absolute_deviation -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_04223426494_p004_mean_absolute_deviation/verify_20260713_04223426494_p004_mean_absolute_deviation.c --no-exec-info`
  stderr:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT ... :1:9`
  This is the first `<` in `#include <stdbool.h>`.

- Verified workaround that lets QCP parse but violates audit:
  after temporarily replacing the six standard-library angle includes with QCP-parseable quoted include style, the same symexec command succeeds and generates the target `.v` files, with empty `p004_mean_absolute_deviation_proof_manual.v`.
  However, `SeparationLogic/examples/CAV/verify_20260713_04223426494_p004_mean_absolute_deviation/run_audit.sh`
  hard-checks the stripped executable token stream and rejects that change as:
  `executable C changed after stripping comments/QCP annotations`.

- Result:
  the current case cannot simultaneously satisfy:
  1. runner/source-integrity requirement to preserve the original executable source text, and
  2. QCP symexec parser requirement that rejects the original angle-include form.

- Read references used:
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
  `.agents/skills/final-check/docs/final-check-guide.md`
  `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
  `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`

- Blocker classification:
  contract_program_mismatch_blocker
  The active case contract/running constraints require preserving the original executable source text, but QCP cannot symbolically execute that preserved source form. This cannot be repaired by annotation or proof edits inside the allowed workspace.

Final Result: Fail
