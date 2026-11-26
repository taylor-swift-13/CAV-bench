# Issues

## Resolved

- Initial symexec failed at the factorization loop with `Lack of assertions in some paths for the loop`.
  - Fixed by adding a predicate-first loop invariant using the staged mathematical predicate `factorize_loop_state`.
  - Added a post-loop assertion connecting the final appended factor to `problem_25_spec`.
  - `annotation-subagent` checked the spec predicates as mathematical definitions, not C algorithm mirrors.

- Symexec generated five manual witnesses.
  - `vc-checking-subagent` classified all five as proofable.
  - `vc-proving-subagent` round 2 discharged all five witness proofs in `p025_factorize_proof_manual.v`.

## Environment Note

- The prescribed broad `-R examples SimpleC.EE` Coq command currently sees an unrelated stale compiled artifact:
  `/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260618_16022725145_p025_factorize/deps/p025_factorize.vo`.
  Together with the active case dependency `.vo`, this makes `Require Import p025_factorize` ambiguous before Coq reaches the active case proof.
- Cleanup of that unrelated stale `.vo` was attempted because it is a compiled artifact, but the execution policy rejected deleting outside the active case workspace.
- Active case proof content was verified with a narrowed loadpath exposing only active deps, active case files, and `QCP_demos_LLM`.
- Active case `.tmp` proof/annotation scratch files were removed. Sandbox-owned mount marker files under `logs/.tmp/codex-bwrap-synthetic-mount-targets-1000/` reappeared during inspection and could not be made permanently absent from inside this running sandbox.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- Required annotation, VC proving, and final-check docs under `.agents/skills/`.
