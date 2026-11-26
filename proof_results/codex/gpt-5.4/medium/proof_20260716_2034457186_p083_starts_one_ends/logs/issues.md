Proof-stage issues for `p083_starts_one_ends`

- Symexec was run exactly once from `QualifiedCProgramming/` with the runner-specified command and succeeded, generating `p083_starts_one_ends_goal.v`, `p083_starts_one_ends_proof_auto.v`, `p083_starts_one_ends_proof_manual.v`, and `p083_starts_one_ends_goal_check.v`.
- Initial compile attempts exposed only manual-proof gaps in `p083_starts_one_ends_proof_manual.v`. The proof work stayed in that file only.
- `starts_one_ends_safety_wit_8`: fixed by proving the upper bound on `out * 10` from `out = 18 * 10^(i-2)` and `2 <= i <= n_pre <= 9`.
- `starts_one_ends_entail_wit_2`: fixed by rewriting `10^((i+1)-2)` with `Z.pow_add_r` and normalizing the arithmetic step.
- `starts_one_ends_return_wit_1` and `starts_one_ends_return_wit_2`: fixed by unfolding `problem_83_spec_z` / `problem_83_spec`, handling the bounded `n_pre` cases, and converting the returned `Z` expression to the nat-based spec shape with `Z2Nat` lemmas.
- Reference files read during proof work:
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
  - `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  - `.agents/skills/group-worker-proving/docs/reference-cases.md`
  - `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/final-check/docs/final-check-guide.md`
  - `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`
  - `SeparationLogic/examples/Applications_human/convex_hull/graham_scan_dedup_proof_manual.v`
  - `SeparationLogic/examples/Applications_human/convex_hull/graham_scan_proof_manual.v`
- Final checks completed:
  - Sequential compile order: deps -> goal -> proof_auto -> proof_manual -> goal_check
  - `run_audit.sh` passed with source-integrity checks and full compile replay

Final Result: Success
