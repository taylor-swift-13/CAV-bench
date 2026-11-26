# Issues

## toolchain_audit_conflict

- Symexec on the original staged file fails before annotation/proof, at parse time.
- Command used from `QualifiedCProgramming`:
  ```bash
  linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0518059181_p030_get_positive/p030_get_positive_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0518059181_p030_get_positive/p030_get_positive_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0518059181_p030_get_positive/p030_get_positive_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0518059181_p030_get_positive -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0518059181_p030_get_positive/verify_20260713_0518059181_p030_get_positive.c --no-exec-info
  ```
- Original parse failures observed on the staged executable text:
  - line 1: `syntax error, unexpected PT_LESS` at `#include <stdbool.h>`
  - after minimal syntax-normalization attempts: `size_t`, `NULL`, and `out.size++` also produced parser/front-end errors
- A syntax-normalized variant was enough to make `symexec` reach end-of-file and generate empty manual obligations, but that required changing executable tokens.
- The active case audit script at `SeparationLogic/examples/CAV/verify_20260713_0518059181_p030_get_positive/run_audit.sh` rejects any executable-token change after stripping comments/QCP annotations, via `normalize_c_without_annotations(text) != expected_executable`.
- Therefore the current case has a runner-level conflict:
  - keep the staged executable text unchanged: audit passes, QCP parser fails
  - normalize the executable text so QCP parser succeeds: symexec passes, audit fails
- This is not a proof failure and not a contract/program semantic mismatch; it is a toolchain/audit boundary conflict on the staged C surface syntax.

## reference_reads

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
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/Applications_human/cnf_trans/cnf_trans.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0518059181_p030_get_positive/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0518059181_p030_get_positive/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0518059181_p030_get_positive/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0518059181_p030_get_positive/logs/agent_last_message_20260713_051805.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
