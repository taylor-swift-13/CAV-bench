Case: `p136_largest_smallest_integers`

1. The staged C file was missing a loop invariant strong enough to connect the running `(maxneg, minpos)` pair with the prefix of `input_l`.
2. The fix was to state the prefix summary with the provided mathematical predicate `largest_smallest_prefix(i, input_l, maxneg, minpos)` together with the stable array and size facts.
3. After regenerating the VC files, all manual obligations in `p136_largest_smallest_integers_proof_manual.v` were discharged with direct proofs over the supplied spec predicates; no helper lemmas, extra imports, `Admitted`, or extra `Axiom` were introduced.
4. The dependency-ordered final-check sequence succeeded: `symexec`, deps `coqc`, goal `coqc`, `proof_auto` `coqc`, `proof_manual` `coqc`, and `goal_check` `coqc`.

Final Result: Success
