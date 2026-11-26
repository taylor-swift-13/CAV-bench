# Issues

## toolchain_input_blocker

The exact required symexec command fails on the active C source before annotation or proof:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT
QCP_examples/CAV/verify_20260713_02172711727_p002_truncate_number/verify_20260713_02172711727_p002_truncate_number.c:1:9
```

The failure is caused by the original executable source containing system includes such as `#include <stdbool.h>`. The active audit script records those tokens as part of the required executable source, so replacing them with quoted QCP includes or deleting them would violate source integrity.

I tested a temporary copy under the active Coq `.tmp/` directory. After removing the system includes, QCP then failed because `floorf` was undeclared. After adding a temporary C prototype `float floorf(float);`, symexec completed and generated no manual proof obligations. This confirms the remaining blocker is the required original token stream versus QCP parser/declaration requirements, not a manual VC proof issue.

No contract was present in the staged C (`expected_contracts = []` in the active audit script), and no source annotation/proof edit can make the exact required symexec command accept the original angle-bracket includes while preserving the executable token stream.

Reference files read:

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/group-worker-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- available QCP annotation/proof/final-check docs under `.agents/skills/`

Requested files not present at exact paths:

- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/vc-proving/docs/`

## Agent Protocol Violation

- Reason: `agent_declared_fail_without_contract_program_mismatch_blocker`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_02172711727_p002_truncate_number/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_02172711727_p002_truncate_number/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_02172711727_p002_truncate_number/logs/audit_check_coqc.log`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_02172711727_p002_truncate_number/logs/agent_last_message_20260713_021727.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
