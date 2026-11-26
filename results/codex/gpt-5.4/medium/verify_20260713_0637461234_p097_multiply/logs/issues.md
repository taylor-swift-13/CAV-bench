# Issues

- Source integrity constraint from `run_audit.sh` requires the active C file to remain executable-identical to the original program after stripping comments/QCP annotations, and also requires `expected_contracts = []`.
- With the original file preserved, running the required symexec command fails before annotation/proof generation:

```text
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_0637461234_p097_multiply/verify_20260713_0637461234_p097_multiply.c
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0637461234_p097_multiply/verify_20260713_0637461234_p097_multiply.c:1:9
```

- The failure is triggered by line 1 `#include <stdbool.h>`. QCP parser expects a quoted include token, but changing the include form or adding an `abs` prototype/contract changes the executable token stream and fails the runner source-integrity check.
- `run_audit.sh` also rejects adding function contracts because it checks `expected_contracts = []`.
- Result: this case is blocked by a runner/toolchain inconsistency before any valid annotation, symexec-generated VC, or manual proof work can begin inside the allowed edit boundary.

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
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/reference-cases.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `QualifiedCProgramming/.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/gcd.c`
- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0637461234_p097_multiply/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0637461234_p097_multiply/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0637461234_p097_multiply/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0637461234_p097_multiply/logs/agent_last_message_20260713_063746.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
