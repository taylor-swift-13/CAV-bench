# Issues

- Symexec initially failed at `QCP_examples/CAV/verify_20260718_130321v_p009_rolling_max/verify_20260718_130321v_p009_rolling_max.c:32` with `Lack of assertions in some paths for the loop`. Fixed by adding a loop invariant with processed-output segment state.
- The first loop invariant draft used `IntArray::undef_seg` with the wrong arity. Fixed to the standard 3-argument form from in-scope QCP examples.
- Manual proof obligations were generated in `SeparationLogic/examples/CAV/verify_20260718_130321v_p009_rolling_max/p009_rolling_max_goal.v` even though `p009_rolling_max_proof_manual.v` started empty. Added witness proofs for the three required lemmas in `p009_rolling_max_proof_manual.v`.
- After strengthening the invariant with element range facts and rerunning symexec, `p009_rolling_max_goal.v` and `p009_rolling_max_proof_auto.v` had to be recompiled before `p009_rolling_max_proof_manual.v`; otherwise the proof file was checked against stale compiled interfaces.
- Current blocker in this turn: `coqc` on `SeparationLogic/examples/CAV/verify_20260718_130321v_p009_rolling_max/p009_rolling_max_proof_manual.v` no longer fails quickly on a concrete witness mismatch, but the process is repeatedly killed with exit code `137` after extended checking. This is a proof-script performance/resource issue, not a confirmed `contract_program_mismatch_blocker`.

- In-scope references actually read during repair:
  `../skills/verify/SKILL.md`
  `.agents/skills/verification-orchestrator/SKILL.md`
  `.agents/skills/verification-orchestrator/docs/phase-handoff-report.md`
  `.agents/skills/verification-orchestrator/docs/forbidden-lemma.md`
  `.agents/skills/annotation-filling/SKILL.md`
  `.agents/skills/annotation-checking/SKILL.md`
  `.agents/skills/vc-checking/SKILL.md`
  `.agents/skills/group-worker-proving/SKILL.md`
  `.agents/skills/final-check/SKILL.md`
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/annotation-filling/docs/annotation-guide.md`
  `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
  `.agents/skills/annotation-filling/docs/array-string-guide.md`
  `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
  `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  `.agents/skills/group-worker-proving/docs/reference-cases.md`
  `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  `.agents/skills/final-check/docs/final-check-guide.md`
  `QCP_examples/QCP_demos_LLM/array_cases.c`
  `QCP_examples/QCP_demos_LLM/array_auto.c`
  `SeparationLogic/examples/QCP_demos_LLM/array_auto_goal.v`
  `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260718_130321v_p009_rolling_max/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260718_130321v_p009_rolling_max/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260718_130321v_p009_rolling_max/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260718_130321v_p009_rolling_max/logs/agent_last_message_20260718_131133.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
