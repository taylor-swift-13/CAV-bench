1. Verification-friendly API rewrite: attempt 1 used a by-value `StrArray` result and a postcondition over `__return.size` / `__return.data`. That shape is what triggered the QCP wellformed failure (`Cannot take the address of an rvalue`). The repaired contract now returns a heap-allocated `StrArray *`, so the postcondition can use supported `__return->size` / `__return->data` field expressions while preserving the returned payload semantics.

2. Reference implementation mismatch: the provided sketch only checked `' '` when deciding whether to split on whitespace. `../mid/humaneval/p125_split_words.c` keeps the problem-statement behavior instead and recognizes the standard ASCII whitespace set (`' '`, `'\t'`, `'\n'`, `'\v'`, `'\f'`, `'\r'`).

3. Allocator modeling: `malloc` remains an explicit total-success stub (`__return != 0`). This keeps the contract stage focused on the returned string payload, but it is still an idealization and not a full heap-allocation model.

4. Official runner availability: `check_spec_wellformed` is still not available in the current shell (`command not found`), so the exact repo runner could not be executed locally on this retry. The known rvalue-field trigger from attempt 1 has been removed from `../mid/humaneval/p125_split_words.c`, but an external rerun of the official gate is still required to confirm `well_formed`.
