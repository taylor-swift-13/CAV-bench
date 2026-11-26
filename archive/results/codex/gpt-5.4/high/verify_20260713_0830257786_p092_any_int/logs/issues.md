# Issues

## runner_input_frontend_blocker

- Symexec command run from `QualifiedCProgramming`:
  ```bash
  linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0830257786_p092_any_int/p092_any_int_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0830257786_p092_any_int/p092_any_int_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0830257786_p092_any_int/p092_any_int_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0830257786_p092_any_int -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0830257786_p092_any_int/verify_20260713_0830257786_p092_any_int.c --no-exec-info
  ```
- Observed failure:
  ```text
  Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_0830257786_p092_any_int/verify_20260713_0830257786_p092_any_int.c
  fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0830257786_p092_any_int/verify_20260713_0830257786_p092_any_int.c:1:9
  ```
- The failing token is the first system-header include:
  ```c
  #include <stdbool.h>
  ```
- The active staged C file is only an external declaration plus contract:
  ```c
  int he_external_round(double x)
  /*@ Require emp
      Ensure he_round_spec(x, __return)
  */;
  ```
- No target files existed before the symexec attempt under `SeparationLogic/examples/CAV/verify_20260713_0830257786_p092_any_int/`; only `deps/p092_any_int.v` and `run_audit.sh` were present.
- This is not a proof obligation failure and not a contract/program semantic mismatch. The QCP front-end rejects the immutable staged source before VC generation.
- I did not modify the active C file because the runner integrity check in `run_audit.sh` requires the executable tokens to remain exactly:
  - `#include <stdbool.h>`
  - `#include <stddef.h>`
  - `#include <stdlib.h>`
  - `#include <math.h>`
  - `#include <string.h>`
  - `#include <stdio.h>`
  - followed by the existing `he_external_round` declaration and contract.
- Because the parser expects `PT_STRINGLIT` at `#include`, any fix that converts angle-bracket includes to quoted includes would change the executable tokens and violate the runner integrity check.

## Read references used

- Repo-level verify skill: `../skills/verify/SKILL.md`
- QCP workflow skills:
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
- Related official examples inspected:
  - `QCP_examples/Applications_human/minigmp/mini-gmp.h`
  - `QCP_examples/QCP_demos_LLM/sll_auto.c`

## Current conclusion

- Current mirror is not ready for runner acceptance.
- No `Final Result: Success` line is written because symexec never reached VC generation.
- No `Final Result: Fail` line is written because this blocker is not `contract_program_mismatch_blocker`.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0830257786_p092_any_int/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0830257786_p092_any_int/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0830257786_p092_any_int/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0830257786_p092_any_int/logs/agent_last_message_20260713_083025.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
