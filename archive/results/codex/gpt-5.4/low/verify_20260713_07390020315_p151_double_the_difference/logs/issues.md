## Issue 1: fixed symexec parser rejects the staged C file at line 1

- Symptom: the required symexec command fails before generating/refreshing artifacts.
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_07390020315_p151_double_the_difference/p151_double_the_difference_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_07390020315_p151_double_the_difference/p151_double_the_difference_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_07390020315_p151_double_the_difference/p151_double_the_difference_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_07390020315_p151_double_the_difference -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_07390020315_p151_double_the_difference/verify_20260713_07390020315_p151_double_the_difference.c --no-exec-info`
- Error:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_07390020315_p151_double_the_difference/verify_20260713_07390020315_p151_double_the_difference.c:1:9`
- Local diagnosis:
  the parser stops on the first `#include <stdbool.h>` token sequence. The staged file matches the runner audit's expected executable token stream, so changing the include form would violate the source-integrity check in `SeparationLogic/examples/CAV/verify_20260713_07390020315_p151_double_the_difference/run_audit.sh`.
- Impact:
  runner acceptance cannot succeed because `run_audit.sh` fails at the symexec step before any proof obligations are considered.

## Checked state

- Read skill/docs used for this attempt:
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
  - searched allowed examples/tutorials for `Extern Coq`, `he_round_spec`, and include/spec patterns
- Current Coq files under `SeparationLogic/examples/CAV/verify_20260713_07390020315_p151_double_the_difference/` are all zero-length:
  - `p151_double_the_difference_goal.v`
  - `p151_double_the_difference_proof_auto.v`
  - `p151_double_the_difference_proof_manual.v`
  - `p151_double_the_difference_goal_check.v`
- The dependency-ordered `coqc` sequence succeeds only because the four target `.v` files are empty.
- `run_audit.sh` was executed and failed at the same fixed symexec command.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07390020315_p151_double_the_difference/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07390020315_p151_double_the_difference/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07390020315_p151_double_the_difference/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_07390020315_p151_double_the_difference/logs/agent_last_message_20260713_073900.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
