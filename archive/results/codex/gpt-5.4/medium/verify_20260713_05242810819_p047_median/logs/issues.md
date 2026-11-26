# Issues

## tooling_parser_blocker

- Stage: `symexec`
- Command:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_05242810819_p047_median/p047_median_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_05242810819_p047_median/p047_median_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_05242810819_p047_median/p047_median_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_05242810819_p047_median -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_05242810819_p047_median/verify_20260713_05242810819_p047_median.c --no-exec-info
```

- Observed error:

```text
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_05242810819_p047_median/verify_20260713_05242810819_p047_median.c
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_05242810819_p047_median/verify_20260713_05242810819_p047_median.c:1:9
```

- Local diagnosis:
  - The parser fails on line 1 at `#include <stdbool.h>`, before any annotation, symexec, VC generation, or proof work begins.
  - The case-local audit script `SeparationLogic/examples/CAV/verify_20260713_05242810819_p047_median/run_audit.sh` checks source integrity and requires the executable token stream to remain exactly the staged one, including the current `#include <...>` directives.
  - The same audit script also requires the function-contract list to remain exactly `[]`, so adding a function-level `Require`/`Ensure` contract is not allowed.
  - Within the allowed edit boundary, there is no legal change that can both:
    - preserve the executable token stream demanded by `run_audit.sh`, and
    - transform the parser-visible `#include <...>` syntax into the `PT_STRINGLIT` form expected by `symexec`.
  - Official in-scope examples searched during diagnosis did not provide a `qsort` case or a `float` array case to reuse, and no in-scope C example using `#include <...>` was found outside this staged case.

- Read references used:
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
  - `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  - `.agents/skills/final-check/docs/final-check-guide.md`
  - `QCP_examples/QCP_demos_LLM/sortArray.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sortArray_lib.v`
  - `QCP_examples/CAV/verify_20260713_05242810819_p047_median/verify_20260713_05242810819_p047_median.c`
  - `QCP_examples/CAV/verify_20260713_05242810819_p047_median/verification_stdlib.h`
  - `QCP_examples/CAV/verify_20260713_05242810819_p047_median/verification_list.h`
  - `SeparationLogic/examples/CAV/verify_20260713_05242810819_p047_median/deps/p047_median.v`
  - `SeparationLogic/examples/CAV/verify_20260713_05242810819_p047_median/run_audit.sh`

- Current result:
  - This is a tooling/parser blocker in the staged source, not a proved `contract_program_mismatch_blocker`.
  - No `Final Result:` line is written here because the user policy only permits `Final Result: Success` on a fully accepted mirror, or `Final Result: Fail` on a confirmed `contract_program_mismatch_blocker`.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05242810819_p047_median/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05242810819_p047_median/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05242810819_p047_median/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05242810819_p047_median/logs/agent_last_message_20260713_052428.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
