# Issues

## 1. QCP parser rejected the staged C headers

- Symptom: the prescribed `linux-binary/symexec` command failed immediately on `QCP_examples/CAV/verify_20260713_05405214210_p053_add/verify_20260713_05405214210_p053_add.c:1:9`.
- Key error: `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`.
- Cause: the staged file used standard-library angle-bracket includes; the local QCP parser accepted quoted verification headers instead.
- Resolution: normalized the staged case to the QCP header style with `#include "verification_stdlib.h"` and `#include "verification_list.h"` while leaving the executable body unchanged.

## 2. Symexec succeeded and generated an empty-VC case

- Command used:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_05405214210_p053_add/p053_add_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_05405214210_p053_add/p053_add_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_05405214210_p053_add/p053_add_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_05405214210_p053_add -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_05405214210_p053_add/verify_20260713_05405214210_p053_add.c --no-exec-info
```

- Result: success.
- Generated shape: `SeparationLogic/examples/CAV/verify_20260713_05405214210_p053_add/p053_add_goal.v` contains no witness obligations; `p053_add_proof_manual.v` remains empty.

## 3. Final Coq compile is blocked by missing prebuilt library artifacts

- Failure gate: compile of `SeparationLogic/examples/CAV/verify_20260713_05405214210_p053_add/p053_add_goal.v`.
- Key error:

```text
File "./examples/CAV/verify_20260713_05405214210_p053_add/p053_add_goal.v", line 10, characters 0-67:
Error: Cannot find a physical path bound to logical path
int_auto with prefix AUXLib.
```

- Reproduction command:

```bash
cd SeparationLogic && coqc -Q examples/CAV/verify_20260713_05405214210_p053_add/deps '' -R flocq/src Flocq -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R stdlib SimpleC.StdLib -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib -R MaxMinLib MaxMinLib -R GraphLib GraphLib -R SumLib SumLib -R tracelib TraceLib -R coq-record-update/src RecordUpdate -Q algorithms Algorithms examples/CAV/verify_20260713_05405214210_p053_add/p053_add_goal.v
```

- Local diagnosis:
  - `SeparationLogic/auxlibs/int_auto.v` exists, but the compiled artifact `SeparationLogic/auxlibs/int_auto.vo` is missing in this mirror.
  - `SeparationLogic/auxlibs/ListLib.vos`/`.vok` exist, but the corresponding `.vo` is also absent.
  - Because the user boundary only permits writes inside the active case workspace, I did not build missing global library artifacts outside the case directory.

## References Read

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
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_goal.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05405214210_p053_add/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05405214210_p053_add/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_05405214210_p053_add/logs/agent_last_message_20260713_054052.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
