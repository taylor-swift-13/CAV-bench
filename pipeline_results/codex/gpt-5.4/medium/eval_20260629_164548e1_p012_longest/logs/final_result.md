# Final Result

## Judge Items

- Precondition strength: Pass. The `Require` clause at `p012_longest.c:34-37` matches the intended domain of an array of valid C strings and only adds bounds needed for `int`-indexed iteration and `strlen`'s `INT_MAX` contract.
- Precondition safety: Pass. `rows_well_formed_12` and `CharPtrArray2::full` ensure each accessed pointer names a valid string, and the size/length bounds are sufficient for the loop and `strlen` call.
- Postcondition strength: Pass. The empty case is explicit, and the non-empty case uses `problem_12_spec_some_z` to state maximal string length plus the strict-before-`best_idx` condition that enforces "return the first longest string."
- Soundness: Pass. The implementation updates the result only on `len > best`, so it returns `NULL` on empty input and otherwise returns exactly the first index whose string length is globally maximal.
- Parameter coverage: Pass. Both parameters are fully modeled: `strings_size` constrains the domain and case split, while `strings` is connected to logical contents through `rows` and reconstructed in the post-state.
- Path coverage: Pass. The contract covers the only observable behavior split in the code: `strings_size == 0` versus `strings_size > 0`; the tie-handling path is captured by the strict inequality for earlier indices in `problem_12_spec_some_z`.
- Completeness: Pass. The companion predicates in `p012_longest.v` are defined and mathematically characterize the result without mirroring the C loop, so the contract fully specifies behavior on the problem's legal input domain.

Spec verdict: Correct
Judge verdict: Pass
Final Result: Success
