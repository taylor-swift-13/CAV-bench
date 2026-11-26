## Issues

1. `symexec` initially failed at the `strstr` call in `verify_20260627_14405915848_p007_filter_by_substring.c`.
   - Error: `Cannot derive the precondition of function strstr`.
   - Cause: the loop annotation did not expose the current row payload as a string resource, and the output pointer-array state was too weak around the hit/miss branches.
   - Fix: rewrote the loop invariant and branch assertions to track:
     - `filter_substring_state_7(rows, substring_l, i, output_rows)`
     - current row pointer/resource via `CharPtrArray2::missing_i(...)`
     - `store_string` facts for the current row payload
     - output pointer buffer as `PtrArray::seg(...) * PtrArray::undef_seg(...)`
     - hit/miss branch facts via `substring_match_z_7(...)` and its negation

2. After `symexec`, `goal_check.v` failed because `p007_filter_by_substring_proof_manual.v` was empty.
   - Error: missing `proof_of_filter_by_substring_entail_wit_1` and related manual witness fields in `VC_Correctness`.
   - Fix: filled `p007_filter_by_substring_proof_manual.v` with the required witness proofs for the current mirror, aligned to the current logical path `SimpleC.EE.CAV.verify_20260627_14405915848_p007_filter_by_substring`.

3. Final audit status:
   - `symexec` reached end of file.
   - `deps -> goal -> proof_auto -> proof_manual -> goal_check` all compiled.
   - No `Admitted` or extra `Axiom` hits in the handwritten proof/manual deps checked for this case.
   - No forbidden lemma hits in `p007_filter_by_substring_proof_manual.v` or `deps/p007_filter_by_substring.v`.

Final Result: Success
