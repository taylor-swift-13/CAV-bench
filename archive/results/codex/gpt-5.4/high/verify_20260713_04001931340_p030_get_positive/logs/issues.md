# Issues

## Hard blocker: QCP parser rejects the staged source before annotation/proof work starts

- Symexec command used from `QualifiedCProgramming/`:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_04001931340_p030_get_positive/p030_get_positive_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_04001931340_p030_get_positive/p030_get_positive_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_04001931340_p030_get_positive/p030_get_positive_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_04001931340_p030_get_positive -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_04001931340_p030_get_positive/verify_20260713_04001931340_p030_get_positive.c --no-exec-info
```

- Observed failure:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_04001931340_p030_get_positive/verify_20260713_04001931340_p030_get_positive.c:1:9
```

- The failing token is the first system-header include:

```c
#include <stdbool.h>
```

- `run_audit.sh` for this case simultaneously enforces:
  - the executable C token stream must stay identical after stripping comments/QCP annotations;
  - the function-level contract list must remain empty.

- Because of that combination, there is no verified-in-place repair available inside the stated boundary:
  - replacing angle-bracket includes with quoted mirror headers would change the executable token stream and violate the audit;
  - leaving the source unchanged keeps `symexec` blocked before any annotation or VC generation can proceed.

- No annotation, contract, or proof edits were applied to the active case files.

## Files and references read

- Repo-level verify skill:
  - `../skills/verify/SKILL.md`
- QCP official skills:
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
  - `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
  - `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  - `.agents/skills/group-worker-proving/docs/reference-cases.md`
  - `.agents/skills/final-check/docs/final-check-guide.md`
- Case files:
  - `QCP_examples/CAV/verify_20260713_04001931340_p030_get_positive/verify_20260713_04001931340_p030_get_positive.c`
  - `SeparationLogic/examples/CAV/verify_20260713_04001931340_p030_get_positive/deps/p030_get_positive.v`
  - `SeparationLogic/examples/CAV/verify_20260713_04001931340_p030_get_positive/run_audit.sh`
  - `QCP_examples/CAV/verify_20260713_04001931340_p030_get_positive/verification_stdlib.h`
- Minimal related official example read:
  - `QCP_examples/Applications_human/cnf_trans/cnf_trans.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04001931340_p030_get_positive/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04001931340_p030_get_positive/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04001931340_p030_get_positive/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04001931340_p030_get_positive/logs/agent_last_message_20260713_040020.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
