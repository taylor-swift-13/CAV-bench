# p058_common issues

## Resolved

- Symexec initially failed at `QCP_examples/CAV/verify_20260616_17451513134_p058_common/verify_20260616_17451513134_p058_common.c:54` with `Lack of assertions in some paths for the loop!`.
- Fixed by adding full `Inv Assert` annotations for:
  - `contains` loop
  - `p058_common` main loop
- Adjusted the main-loop array resources from `IntArray::full` to `IntArray::seg` so both `contains(...)` calls can consume their required preconditions directly.
- After the annotation fix, `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260616_17451513134_p058_common/verify_20260616_17451513134_p058_common.c --no-exec-info` reaches end of file and regenerates:
  - `SeparationLogic/examples/CAV/verify_20260616_17451513134_p058_common/p058_common_goal.v`
  - `SeparationLogic/examples/CAV/verify_20260616_17451513134_p058_common/p058_common_proof_auto.v`
  - `SeparationLogic/examples/CAV/verify_20260616_17451513134_p058_common/p058_common_goal_check.v`

## Current blocker

- The required audit now fails before manual proof compilation because the staged bare spec dependency is missing:
  - expected by audit: `SeparationLogic/examples/CAV/verify_20260616_17451513134_p058_common/deps/p058_common.v`
  - actual audit error:
    - `Cannot open examples/CAV/verify_20260616_17451513134_p058_common/deps`
    - `Can't find file ./examples/CAV/verify_20260616_17451513134_p058_common/deps/p058_common.v`
- This is not a `contract_program_mismatch_blocker`. It is a runner/staging blocker outside the allowed write scope because the prompt marks the deps directory as staged read-only input and explicitly forbids writing staged bare spec deps manually.

## References read

- Repo-level verify skill:
  - `../skills/verify/SKILL.md`
- QCP skills and docs:
  - `.agents/skills/verification-orchestrator/SKILL.md`
  - `.agents/skills/verification-orchestrator/docs/use-notes.md`
  - `.agents/skills/verification-orchestrator/docs/phase-ownership.md`
  - `.agents/skills/verification-orchestrator/docs/state-machine.md`
  - `.agents/skills/verification-orchestrator/docs/artifact-templates.md`
  - `.agents/skills/verification-orchestrator/docs/delegation-contracts.md`
  - `.agents/skills/verification-orchestrator/docs/invalidation-rules.md`
  - `.agents/skills/annotation-filling/SKILL.md`
  - `.agents/skills/annotation-filling/docs/use-notes.md`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
  - `.agents/skills/annotation-filling/docs/reference-cases.md`
  - `.agents/skills/annotation-filling/docs/symexec-refresh.md`
  - `.agents/skills/annotation-checking/SKILL.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/vc-checking/SKILL.md`
  - `.agents/skills/vc-checking/docs/use-notes.md`
  - `.agents/skills/vc-checking/docs/checking-workflow.md`
  - `.agents/skills/vc-checking/docs/common-failure-signals.md`
  - `.agents/skills/vc-proving/SKILL.md`
  - `.agents/skills/vc-proving/docs/use-notes.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/vc-proving/docs/reference-cases.md`
  - `.agents/skills/final-check/SKILL.md`
  - `.agents/skills/final-check/docs/use-notes.md`
  - `.agents/skills/final-check/docs/symexec-refresh.md`
  - `.agents/skills/final-check/docs/coq-compilation.md`
  - `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- Official examples / tutorials used for this case:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_LLM/sortArray.c`
  - `QCP_examples/QCP_demos_LLM/array_cases.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`
  - `tutorial/T3-assertion-and-invariant.md`
  - `tutorial/T4-symbolic-execution.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_17451513134_p058_common/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_17451513134_p058_common/logs/agent_last_message_20260616_174515.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
