# Issues

- `symexec` initially failed at `QCP_examples/CAV/verify_20260627_1306374496_p012_longest/verify_20260627_1306374496_p012_longest.c:61` on `strlen(cur)` because the annotation did not expose the `store_string` / `missing_i` bridge for the current row pointer.
- `symexec` then failed at `QCP_examples/CAV/verify_20260627_1306374496_p012_longest/verify_20260627_1306374496_p012_longest.c:130` on `return strings[best_idx]` because the final `missing_i` / `data_at` / `CharArray::full` bridge was missing.
- `p012_longest_proof_manual.v` initially carried an outdated `wit_7` theorem name and used forbidden lemma `derivable1_trans`; both were removed by aligning the manual proof to the current `goal.v` theorem list and rewriting the return witness proof with `Left.`.

## Resolution

- Added the loop-level and post-loop assertions around `strlen` and the final return.
- Reused the current case proof structure from the older `p012_longest` example, with theorem names corrected to the current generated VC set.
- Replaced the forbidden lemma usage in `proof_of_longest_return_wit_2` with a direct left-branch proof.
