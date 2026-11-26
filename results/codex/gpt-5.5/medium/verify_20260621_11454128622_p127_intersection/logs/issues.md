# Issues

## Annotation

- Initial staged C had only the function contract; symexec targets were not present.
- `annotation-subagent` reported `qcp-mcp` unavailable in this session, used scratch-only symexec fallback, and identified missing endpoint/length assertions plus the prime loop invariant.
- Applied predicate-first annotations using existing mathematical spec predicates from `deps/p127_intersection.v`: `inter_start`, `inter_end`, `inter_len`, `prime_prefix`, and `problem_127_spec`.
- No `annotation_scratch_lib` / common-case formal lib update was needed.

## Proof

- Symexec generated 12 manual obligations in `p127_intersection_proof_manual.v`.
- `vc-checking-subagent` judged all obligations proofable under the current annotation; no annotation rollback was required.
- `vc-proving-subagent` used serial scratch fallback because runner boundaries did not allow the concurrent worker script pipeline. It returned a compiling helper-free manual proof patch.
- Integrated the manual proof patch. No helper lemmas or common-case formal lib append were needed.

## Final Check

- Final symexec completed successfully and preserved the existing manual proof file.
- Dependency-ordered Coq compile passed for:
  - `deps/p127_intersection.v`
  - `p127_intersection_goal.v`
  - `p127_intersection_proof_auto.v`
  - `p127_intersection_proof_manual.v`
  - `p127_intersection_goal_check.v`
- Review found no `Admitted.` or extra `Axiom` in the hand-written manual proof or staged spec dependency.
- Cleanup removed active case `.tmp` and `.aux` artifacts. `logs/.tmp` contains runner-owned busy mount entries and was left in place.

Final Result: Success
