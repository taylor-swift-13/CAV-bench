Issue: `symexec` parser rejects the staged source before any annotation/proof work can begin.

Case:
- C file: `QCP_examples/CAV/verify_20260713_0420009500_p002_truncate_number/verify_20260713_0420009500_p002_truncate_number.c`
- Coq dir: `SeparationLogic/examples/CAV/verify_20260713_0420009500_p002_truncate_number`

Observed command:
```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0420009500_p002_truncate_number/p002_truncate_number_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0420009500_p002_truncate_number/p002_truncate_number_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0420009500_p002_truncate_number/p002_truncate_number_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0420009500_p002_truncate_number -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0420009500_p002_truncate_number/verify_20260713_0420009500_p002_truncate_number.c --no-exec-info
```

Observed error:
```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0420009500_p002_truncate_number/verify_20260713_0420009500_p002_truncate_number.c:1:9
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_0420009500_p002_truncate_number/verify_20260713_0420009500_p002_truncate_number.c
```

Root cause evidence:
- The parser stops at the first system include token sequence: `#include <stdbool.h>`.
- Case-local `run_audit.sh` requires the executable token stream, after stripping comments/annotations, to remain exactly:
  `#include <stdbool.h> #include <stddef.h> #include <stdlib.h> #include <math.h> #include <string.h> #include <stdio.h> #include "verification_stdlib.h" #include "verification_list.h" float p002_truncate_number(float number) { return number - floorf(number); }`
- The same audit script also requires `expected_contracts = []`, so adding a function `Require`/`Ensure` contract would fail the source-integrity gate even before proof work.

Why this is case-local unblockable:
- Keeping the source as audited preserves `<...>` system includes, but fixed `symexec` rejects them.
- Rewriting those includes into a parser-accepted form would change the audited executable token stream.
- Manual proof work cannot start because `symexec` never produces `*_goal.v`, `*_proof_auto.v`, `*_proof_manual.v`, or `*_goal_check.v`.

Relevant references read:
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
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_tutorial/float.c`

Current status:
- No formal files were edited.
- No generated Coq files were created.
- The blocker is a source-format / parser / audit-boundary conflict, not a proven contract-program mismatch.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0420009500_p002_truncate_number/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0420009500_p002_truncate_number/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0420009500_p002_truncate_number/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0420009500_p002_truncate_number/logs/agent_last_message_20260713_042000.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
