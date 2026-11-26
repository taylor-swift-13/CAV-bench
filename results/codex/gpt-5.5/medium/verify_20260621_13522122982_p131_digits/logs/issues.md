# Issues

## Annotation rework

- Initial generated manual witnesses exposed an annotation gap in `p131_digits_entail_wit_4_1`.
- The odd-branch full assertion preserved `0 <= d <= 9` but dropped the branch fact needed to prove `1 <= prod * d`.
- Fix: added `d % 2 == 1` and `1 <= d` to the odd-branch assertion before `has = 1; prod *= d;`.
- Official symexec succeeded after the annotation refresh.

## Proof work

- Seven manual witnesses were generated and proved in `p131_digits_proof_manual.v`.
- No top-level helper lemmas, definitions, fixpoints, inductives, notations, axioms, or admitted proofs were added.
- Proofs use local assertions inside witness proofs for fuel normalization, quotient/remainder arithmetic, and terminal `digits_state` simplification.

## Final check

- Final symexec reached the end of `p131_digits`.
- Dependency-ordered `coqc` passed for `deps/p131_digits.v`, `p131_digits_goal.v`, `p131_digits_proof_auto.v`, `p131_digits_proof_manual.v`, and `p131_digits_goal_check.v`.
- Manual proof scan found no `Admitted.` and no extra `Axiom`.
