# Issues

## Symexec parser blocker on staged executable source

- Gate: `linux-binary/symexec`
- Command: `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_07095619356_p092_any_int/p092_any_int_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_07095619356_p092_any_int/p092_any_int_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_07095619356_p092_any_int/p092_any_int_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_07095619356_p092_any_int -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_07095619356_p092_any_int/verify_20260713_07095619356_p092_any_int.c --no-exec-info`
- Failing path: `QCP_examples/CAV/verify_20260713_07095619356_p092_any_int/verify_20260713_07095619356_p092_any_int.c`
- Failing location: `1:9`
- Error:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT
```

- The staged executable source that runner audit expects contains system includes with angle brackets:

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdio.h>
```

- `SeparationLogic/examples/CAV/verify_20260713_07095619356_p092_any_int/run_audit.sh` hard-checks that those includes remain in the executable source after stripping comments and QCP annotations. Replacing them with quoted includes makes local `symexec` progress, but then source-integrity audit fails.
- Therefore the current blocker is not a contract/program mismatch. It is a tool/workspace mismatch between:
  `symexec` in this environment, which rejects the staged angle-bracket includes;
  and runner source-integrity requirements, which require preserving those exact includes.

## Additional observations

- After temporarily switching to quoted includes for diagnosis only, `symexec` proceeded far enough to reveal that `he_round_spec` must be declared with type `fp64 -> Z -> Prop`.
- A case-local library was prepared at `SeparationLogic/examples/CAV/verify_20260713_07095619356_p092_any_int/p092_any_int_lib.v` with:
  `Definition he_round_spec (_x : fp64) (ret : Z) : Prop := True.`
- That temporary diagnostic path was reverted for the C executable source because it violates `run_audit.sh` source-integrity checks.

## Read references used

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
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `QualifiedCProgramming/.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/Always_pos.c`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_tutorial/float.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07095619356_p092_any_int/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07095619356_p092_any_int/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07095619356_p092_any_int/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07095619356_p092_any_int/logs/agent_last_message_20260713_070956.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
