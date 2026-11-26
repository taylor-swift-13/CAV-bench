# Issues

- Annotation initially lacked loop invariants for the nested pair scan, so generated VCs were absent.
  - Resolution: added predicate-first invariants using `scanned_i` for the outer loop and `scanned_j` for the inner loop.
- Symexec first failed to reclaim local variable permissions for `j` and then `i`.
  - Resolution: preserved `j` with `has_permission(&j)` in the outer invariant and final assertion, and exposed `i == l_size` at loop exit.
- Manual proof file existed but was empty, so `goal_check.v` reported missing witnesses.
  - Resolution: proved `safety_wit_4` and `entail_wit_1` through `entail_wit_6` in `p043_pairs_sum_to_zero_proof_manual.v`.
- `problem_43_spec` indexes are bounded by `Zlength input_l`, while the loop facts were over `l_size`.
  - Resolution: added `Zlength(input_l) == l_size` to the function contract and loop assertions; manual proofs also use `IntArray.full_Zlength` where needed.

No contract_program_mismatch_blocker was found.
