# Issues

## Annotation

- Initial staged C had function contracts but no loop invariants, so official symexec targets were absent.
- `annotation-subagent` added predicate-first invariants using existing spec predicates from `deps/p104_unique_digits.v`.
- No `annotation_scratch_lib` or common formal lib changes were needed.
- Scratch symbolic execution reported both target functions reached the end successfully.

## Proof

- Official symexec generated 12 manual witness obligations in `p104_unique_digits_proof_manual.v`.
- `vc-checking-subagent` judged all 12 obligations proofable using existing dependency lemmas.
- `vc-proving-subagent` completed scratch proofs without helper lemmas or helper imports; main integrated those witness proofs into the active manual file.

## Final Check

- Final official symexec succeeded and preserved the existing manual proof file.
- Dependency-ordered `coqc` passed for the original dependency, goal, proof_auto, proof_manual, and goal_check.
- Active `p104_unique_digits_proof_manual.v` and `deps/p104_unique_digits.v` scan clean for `Admitted.` and `Axiom`.

Final Result: Success
