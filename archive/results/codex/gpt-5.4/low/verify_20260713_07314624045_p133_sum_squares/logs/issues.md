## Issue 1: Runner-staged executable C is incompatible with the required symexec command

- Date: 2026-07-13
- Active C path: `QCP_examples/CAV/verify_20260713_07314624045_p133_sum_squares/verify_20260713_07314624045_p133_sum_squares.c`
- Active Coq path: `SeparationLogic/examples/CAV/verify_20260713_07314624045_p133_sum_squares`
- Relevant references read:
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
  - `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
  - `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  - `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/reference-cases.md`
  - `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  - `QualifiedCProgramming/.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  - `QualifiedCProgramming/.agents/skills/final-check/docs/final-check-guide.md`
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_LLM/array_cases.c`

### Observed state

- The active annotated C contains only:
  - six system-header includes using angle-bracket form
  - two QCP verification header includes
  - one declaration `int he_external_ceil(double x)` with contract `Require emp Ensure he_ceil_spec(x, __return)`
- It does not contain `p133_sum_squares`.
- `run_audit.sh` explicitly checks that this executable token stream is preserved exactly after stripping comments/annotations.

### Required command that fails

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_07314624045_p133_sum_squares/p133_sum_squares_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_07314624045_p133_sum_squares/p133_sum_squares_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_07314624045_p133_sum_squares/p133_sum_squares_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_07314624045_p133_sum_squares -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_07314624045_p133_sum_squares/verify_20260713_07314624045_p133_sum_squares.c --no-exec-info
```

### Key failure

```text
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_07314624045_p133_sum_squares/verify_20260713_07314624045_p133_sum_squares.c
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_07314624045_p133_sum_squares/verify_20260713_07314624045_p133_sum_squares.c:1:9
```

### Why this blocks normal verification work

- The parser rejects line 1 before any annotation or proof work can begin.
- The failing token is the `<` in `#include <stdbool.h>`.
- Rewriting those includes to quoted includes would change the executable token stream.
- `run_audit.sh` would then fail the source-integrity gate with `executable C changed after stripping comments/QCP annotations`.
- Therefore the active case is internally inconsistent: the required symexec command cannot parse the exact executable C that the runner audit simultaneously requires to remain unchanged.

### Scope judgment

- This is not a `contract_program_mismatch_blocker`.
- This is a runner-staged source / parser compatibility blocker occurring before annotation, VC generation, or manual proof.
- No safe edit inside the allowed writable case files can make both constraints true at once.

### Result

- No formal source edits were applied.
- No annotation/proof retry could proceed because the first required symexec step is blocked by the immutable staged executable form.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07314624045_p133_sum_squares/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07314624045_p133_sum_squares/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07314624045_p133_sum_squares/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07314624045_p133_sum_squares/logs/agent_last_message_20260713_073146.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
