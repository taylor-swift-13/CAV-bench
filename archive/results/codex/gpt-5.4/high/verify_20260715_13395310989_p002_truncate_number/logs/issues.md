# Issues

1. Manual VC `truncate_number_return_wit_1` remained after symexec.
Phenomenon: `p002_truncate_number_proof_manual.v` contained one admitted witness proof.
Cause: the generated witness uses the C remainder operator `%` while `problem_2_spec_z` in `deps/p002_truncate_number.v` is stated with `Z.modulo`.
Resolution: discharged the witness directly in `p002_truncate_number_proof_manual.v` with `Z.rem_mod_nonneg` and `Z.rem_bound_pos` under the existing preconditions `0 <= numerator` and `0 < denominator`.

2. Local Coq compile hit a stale library-name collision.
Phenomenon: `coqc` reported `Required library p002_truncate_number matches several files in path`.
Cause: a sibling generated CAV workspace contained stale compiled artifacts for another bare library named `p002_truncate_number`.
Resolution: removed the conflicting stale compiled spec artifacts from that sibling workspace, then reran the ordered compile sequence.

3. Reference material actually read for this repair.
Repo-level rule: `../skills/verify/SKILL.md`
QCP skills: `.agents/skills/verification-orchestrator/SKILL.md`, `.agents/skills/annotation-filling/SKILL.md`, `.agents/skills/annotation-checking/SKILL.md`, `.agents/skills/vc-checking/SKILL.md`, `.agents/skills/group-worker-proving/SKILL.md`, `.agents/skills/final-check/SKILL.md`
QCP docs: `.agents/skills/verification-orchestrator/docs/phase-handoff-report.md`, `.agents/skills/verification-orchestrator/docs/forbidden-lemma.md`, `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`, `.agents/skills/annotation-filling/docs/annotation-guide.md`, `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`, `.agents/skills/annotation-filling/docs/array-string-guide.md`, `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`, `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`, `.agents/skills/group-worker-proving/docs/reference-cases.md`, `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`, `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`, `.agents/skills/final-check/docs/final-check-guide.md`
Official example read: `SeparationLogic/examples/QCP_demos_LLM/simple_arith/exgcd_proof_manual.v`

Final Result: Success
