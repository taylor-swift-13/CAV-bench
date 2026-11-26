# Issues

1. `symexec` initially failed at `strlen(str)` because QCP could not infer the callee witness parameters from the call site.
Fix:
Added `/*@ where l = l, n = len*/` to the `strlen` call, following the same pattern as `QCP_examples/QCP_demos_LLM/kmp_rel.c`.

2. `symexec` then failed at the `for` loop due to missing loop assertions.
Fix:
Added a predicate-first loop invariant that keeps:
`0 <= i <= n`, `0 <= state <= 4`, `state == subseq_state_prefix(i, l)`, and the unchanged `CharArray::full` resource.

3. After adding the loop invariant, QCP reported local permission reclamation failure for `i` after the loop.
Fix:
Extended the post-loop `Assert` with `i == n` so the live local store for `i` is preserved through the post-loop state.

4. `goal_check.v` failed because manual witnesses were missing from `p132_is_nested_proof_manual.v`.
Fix:
Added direct witness proofs for:
`proof_of_p132_is_nested_entail_wit_1`,
`proof_of_p132_is_nested_entail_wit_2_1` through `proof_of_p132_is_nested_entail_wit_2_9`,
`proof_of_p132_is_nested_entail_wit_3`,
`proof_of_p132_is_nested_return_wit_1`,
`proof_of_p132_is_nested_return_wit_2`.

Reference cases consulted:
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/LLM_bench/Engineering/string/strcpy_proof_manual.v`
- `tutorial/T3-assertion-and-invariant.md`

Cleanup note:
`SeparationLogic/examples/CAV/verify_20260612_1600239522_p132_is_nested/logs/.tmp` still exists because this live Codex session holds runtime-mounted `.agents/.codex` directories there; case-local `.tmp` backups and all `.aux` files were removed.

Final Result: Success
