# Issues

## Tooling blocker: QCP parser rejects preserved source includes

- Symexec command used exactly as provided by the runner prompt:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_06455010295_p111_histogram/p111_histogram_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_06455010295_p111_histogram/p111_histogram_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_06455010295_p111_histogram/p111_histogram_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_06455010295_p111_histogram -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_06455010295_p111_histogram/verify_20260713_06455010295_p111_histogram.c --no-exec-info`
- Reproduced failure:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_06455010295_p111_histogram/verify_20260713_06455010295_p111_histogram.c:1:9`
- The failing token is the first preserved system include:
  `#include <stdbool.h>`
- Runner audit in [run_audit.sh](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260713_06455010295_p111_histogram/run_audit.sh:1) enforces that the stripped executable token stream still contains the original angle-bracket includes, so replacing them with quoted includes would violate the source-integrity gate even though it would likely satisfy the parser.
- Because symexec fails before parsing any annotation, no `goal/proof_auto/proof_manual/goal_check` files are generated, so there is no sound way to proceed to VC proof or final-check inside the current rules.

## Read references used

- Repo skill: `../skills/verify/SKILL.md`
- QCP skills:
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
  - `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  - `.agents/skills/group-worker-proving/docs/reference-cases.md`
  - `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/final-check/docs/final-check-guide.md`
- Relevant example reads:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_LLM/array_cases.c`
  - `QCP_examples/LLM_bench/Engineering/string/strlen.c`
  - `QCP_examples/stdlib/string.h`

Current status: blocked by tooling/rule mismatch before annotation.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06455010295_p111_histogram/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06455010295_p111_histogram/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06455010295_p111_histogram/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_06455010295_p111_histogram/logs/agent_last_message_20260713_064550.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
