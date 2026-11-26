# Issues

- Issue: runner-staged active C is truncated and does not contain the target function `p162_string_to_md5`.
  Symptom:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0714492913_p162_string_to_md5/p162_string_to_md5_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0714492913_p162_string_to_md5/p162_string_to_md5_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0714492913_p162_string_to_md5/p162_string_to_md5_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0714492913_p162_string_to_md5 -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0714492913_p162_string_to_md5/verify_20260713_0714492913_p162_string_to_md5.c --no-exec-info`
  failed immediately with:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in ...verify_20260713_0714492913_p162_string_to_md5.c:1:9`
  Root cause:
  the staged active C file only has 18 lines, starts with unsupported system includes, and ends after a `strlen` prototype. It contains no definition or declaration for `p162_string_to_md5`.
  Evidence:
  `QCP_examples/CAV/verify_20260713_0714492913_p162_string_to_md5/verify_20260713_0714492913_p162_string_to_md5.c`
  line-count: 18

- Issue: staged bare spec dep is also truncated.
  Evidence:
  `SeparationLogic/examples/CAV/verify_20260713_0714492913_p162_string_to_md5/deps/p162_string_to_md5.v`
  contains only:
  `Require Import Coq.ZArith.ZArith.`
  `Require Import Coq.Lists.List.`
  `Import ListNotations.`
  `Local Open Scope Z_scope.`

- Assessment:
  this is not a `contract_program_mismatch_blocker`. It is a staging/input corruption blocker: the active mirror does not contain the program or spec needed to preserve original semantics and complete annotation/symexec/proof work.

- Read references used:
  `../skills/verify/SKILL.md`
  `.agents/skills/verification-orchestrator/SKILL.md`
  `.agents/skills/annotation-filling/SKILL.md`
  `.agents/skills/annotation-checking/SKILL.md`
  `.agents/skills/vc-checking/SKILL.md`
  `.agents/skills/group-worker-proving/SKILL.md`
  `.agents/skills/final-check/SKILL.md`
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/annotation-filling/docs/annotation-guide.md`
  `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
  `.agents/skills/annotation-filling/docs/array-string-guide.md`
  `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/final-check/docs/final-check-guide.md`
  `QCP_examples/stdlib/string.h`
  `QCP_examples/QCP_demos_LLM/kmp_rel.c`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0714492913_p162_string_to_md5/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0714492913_p162_string_to_md5/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0714492913_p162_string_to_md5/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0714492913_p162_string_to_md5/logs/agent_last_message_20260713_071449.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
