Workspace staging blocker

- Active C file is present at `QCP_examples/CAV/verify_20260716_190917v_p045_triangle_area/verify_20260716_190917v_p045_triangle_area.c`.
- Active Coq directory `SeparationLogic/examples/CAV/verify_20260716_190917v_p045_triangle_area/` contains only `deps/`, `logs/`, and `run_audit.sh`; the staged target files `p045_triangle_area_goal.v`, `p045_triangle_area_proof_auto.v`, `p045_triangle_area_proof_manual.v`, and `p045_triangle_area_goal_check.v` are missing.
- Proof-only mode requires an existing generated VC snapshot. No read-only snapshot was found under the active case, including under `logs/`.
- Running the exact provided proof compile command fails immediately with:
  `Error:`
  `Can't find file`
  `./examples/CAV/verify_20260716_190917v_p045_triangle_area/p045_triangle_area_proof_manual.v`

Impact

- No in-scope `proof_manual.v` exists to edit.
- Per prompt constraints, I did not rerun `symexec` in proof-only mode.
- This is a workspace/staging issue, not a `contract_program_mismatch_blocker`.

Reference reads used

- `../skills/verify/SKILL.md`
- `../skills/verify/MODE_PROOF_ONLY.md`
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

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_190917v_p045_triangle_area/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_190917v_p045_triangle_area/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_190917v_p045_triangle_area/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_190917v_p045_triangle_area/logs/agent_last_message_20260716_191318.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
