Observed issue: runner staging blocker in proof-only mode.

Evidence:
- `coqc -v` reports Coq 8.20.1, so the toolchain is present.
- `QCP_examples/CAV/verify_20260716_181524v_p002_truncate_number/verify_20260716_181524v_p002_truncate_number.c` exists.
- `SeparationLogic/examples/CAV/verify_20260716_181524v_p002_truncate_number/` contains `run_audit.sh`, `deps/`, and `logs/`, but none of:
  - `p002_truncate_number_goal.v`
  - `p002_truncate_number_proof_auto.v`
  - `p002_truncate_number_proof_manual.v`
  - `p002_truncate_number_goal_check.v`
- `SeparationLogic/examples/CAV/verify_20260716_181524v_p002_truncate_number/deps/` is empty.
- The prompt requires proof-only mode and explicitly says not to rerun symexec; without the staged generated `.v` files, there is no in-scope proof artifact to edit or dependency-ordered final-check sequence to run.

Impact:
- Cannot inspect or edit `p002_truncate_number_proof_manual.v`.
- Cannot run the required compile sequence because the target `.v` files are absent.
- This is not a `contract_program_mismatch_blocker`; it is a workspace staging problem.

Files inspected:
- `../skills/verify/SKILL.md`
- `../skills/verify/MODE_PROOF_ONLY.md`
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
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/CAV/verify_20260716_181524v_p002_truncate_number/verify_20260716_181524v_p002_truncate_number.c`
- `SeparationLogic/examples/CAV/verify_20260716_181524v_p002_truncate_number/run_audit.sh`

Requested follow-up:
- Restage the active Coq mirror so the four target `.v` files and any required bare deps are present under `SeparationLogic/examples/CAV/verify_20260716_181524v_p002_truncate_number/`.
