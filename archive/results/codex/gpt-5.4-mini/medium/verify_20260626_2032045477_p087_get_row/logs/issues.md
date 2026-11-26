## Issues

1. Symexec failed on the first pass with:
   - `Lack of assertions in some paths for the loop!`
   - location: `QCP_examples/CAV/verify_20260626_2032045477_p087_get_row/verify_20260626_2032045477_p087_get_row.c:81:2`
   - fix: added the prefix-sum loop invariant for `total`.

2. Symexec failed on the second pass with:
   - `Lack of assertions in some paths for the loop!`
   - location: `QCP_examples/CAV/verify_20260626_2032045477_p087_get_row/verify_20260626_2032045477_p087_get_row.c:169:4`
   - fix: added the nested `Inv Assert` for the descending scan loop, matching the earlier solved case structure.

3. The generated `p087_get_row_proof_manual.v` initially existed as an empty stub, which caused `goal_check` to fail with a missing field for `proof_of_get_row_safety_wit_3`.
   - fix: restored the manual proof script from the earlier same-case proof structure and updated the namespace to the current case.

4. No `Admitted` / extra `Axiom` / forbidden lemma hits were found in the final manual proof file or staged dependency file.
