# Issues

## QCP parser blocker

The required canonical symexec command failed before any annotation or proof work could start:

```text
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_03130017724_p047_median/p047_median_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_03130017724_p047_median/p047_median_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_03130017724_p047_median/p047_median_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_03130017724_p047_median -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_03130017724_p047_median/verify_20260713_03130017724_p047_median.c --no-exec-info
```

Failure:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_03130017724_p047_median/verify_20260713_03130017724_p047_median.c:1:9
```

The active C file begins with standard-library angle includes such as `#include <stdbool.h>`. Allowed QCP examples use quoted QCP-local includes; no allowed example search hit used angle includes.

A transient diagnostic symexec stream with standard angle includes removed advanced further, but then failed inside `p047_median` at the `qsort(l, (size_t)l_size, sizeof(float), cmp_float)` call:

```text
fatal error: bison: syntax error, unexpected PT_IDENT, expecting PT_RPAREN in /dev/fd/63:11:21
```

This indicates the current original executable C is outside the accepted QCP parser subset before verification annotations can help. Changing includes, casts, `qsort`, or the executable implementation would violate the source-preservation boundary for this case.

## Generated files

The failed symexec left the four generated target files empty:

```text
p047_median_goal.v: 0 bytes
p047_median_proof_auto.v: 0 bytes
p047_median_proof_manual.v: 0 bytes
p047_median_goal_check.v: 0 bytes
```

Therefore freshness and final-check cannot pass.

## References read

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
- `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `.agents/skills/verification-orchestrator/docs/forbidden-lemma.md`
- `.agents/skills/verification-orchestrator/docs/phase-handoff-report.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03130017724_p047_median/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03130017724_p047_median/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03130017724_p047_median/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03130017724_p047_median/logs/agent_last_message_20260713_031300.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
