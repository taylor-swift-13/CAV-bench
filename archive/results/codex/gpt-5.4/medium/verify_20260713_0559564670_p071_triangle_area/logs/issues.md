# Issues

## Symexec parser blocker

- Stage: `symexec`
- Command:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0559564670_p071_triangle_area/p071_triangle_area_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0559564670_p071_triangle_area/p071_triangle_area_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0559564670_p071_triangle_area/p071_triangle_area_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0559564670_p071_triangle_area -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0559564670_p071_triangle_area/verify_20260713_0559564670_p071_triangle_area.c --no-exec-info
```

- Error:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0559564670_p071_triangle_area/verify_20260713_0559564670_p071_triangle_area.c:1:9
```

- Observation:
  The parser stops at the first system include, `#include <stdbool.h>`. A quick scan of the allowed official example C files and `tutorial/float.c` found no examples using angle-bracket includes; they use bare QCP-compatible source forms instead.

- Constraint impact:
  The runner audit script requires the executable C token stream to remain identical after stripping comments and QCP annotations, so replacing the angle-bracket includes with quoted includes or removing them would violate the staged-source integrity check.

- Effect:
  No target files were generated under `SeparationLogic/examples/CAV/verify_20260713_0559564670_p071_triangle_area/`, so there were no manual VC obligations available to prove.

- Read references used for diagnosis:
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
  - `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
  - `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  - `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/group-worker-proving/docs/reference-cases.md`
  - `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/final-check/docs/final-check-guide.md`
  - `QCP_examples/QCP_demos_tutorial/float.c`

- Current conclusion:
  This is a staged-source / parser compatibility blocker, not a proved `contract_program_mismatch_blocker`.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0559564670_p071_triangle_area/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0559564670_p071_triangle_area/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0559564670_p071_triangle_area/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0559564670_p071_triangle_area/logs/agent_last_message_20260713_055956.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
