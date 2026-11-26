Issue: runner_staging_mismatch_blocker

Observed:
- Active C file `QCP_examples/CAV/verify_20260713_0522222097_p032_find_zero/verify_20260713_0522222097_p032_find_zero.c` contains only system-header includes plus a declaration of `he_external_pow`; it does not contain the target function `p032_find_zero`.
- Active Coq directory `SeparationLogic/examples/CAV/verify_20260713_0522222097_p032_find_zero` initially contains only `deps/p032_find_zero.v` and `run_audit.sh`; no target `p032_find_zero_goal.v`, `p032_find_zero_proof_auto.v`, `p032_find_zero_proof_manual.v`, or `p032_find_zero_goal_check.v` exist.
- `run_audit.sh` source-integrity check hard-codes the current executable text and would reject any executable C change after stripping annotations/comments.
- The required symexec command fails immediately:

  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0522222097_p032_find_zero/p032_find_zero_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0522222097_p032_find_zero/p032_find_zero_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0522222097_p032_find_zero/p032_find_zero_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0522222097_p032_find_zero -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0522222097_p032_find_zero/verify_20260713_0522222097_p032_find_zero.c --no-exec-info`

Key failure:
- `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0522222097_p032_find_zero/verify_20260713_0522222097_p032_find_zero.c:1:9`

Why this is blocking:
- The task requests verification of case `p032_find_zero`, but the staged executable program is a different artifact with no `p032_find_zero` implementation.
- The audit script forbids changing the executable program text to a parseable/actual `p032_find_zero` program.
- Because executable changes are forbidden and no target function exists, annotation/proof edits cannot produce the requested generated VC files or complete the final-check sequence.

Relevant files read:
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
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/CAV/verify_20260713_0522222097_p032_find_zero/verify_20260713_0522222097_p032_find_zero.c`
- `SeparationLogic/examples/CAV/verify_20260713_0522222097_p032_find_zero/deps/p032_find_zero.v`
- `SeparationLogic/examples/CAV/verify_20260713_0522222097_p032_find_zero/run_audit.sh`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0522222097_p032_find_zero/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0522222097_p032_find_zero/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0522222097_p032_find_zero/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0522222097_p032_find_zero/logs/agent_last_message_20260713_052222.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
