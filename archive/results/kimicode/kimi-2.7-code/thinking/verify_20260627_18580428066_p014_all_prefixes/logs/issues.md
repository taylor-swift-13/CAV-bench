# Issues Log: p014_all_prefixes

## Issue 1: Initial symexec failed on `memcpy` precondition
- **Location**: `verify_20260627_18580428066_p014_all_prefixes.c:74`
- **Symptom**: `fatal error: Cannot derive the precondition of function memcpy for spec (null)`
- **Root cause**: The call `memcpy(cur, str, i + 1)` lacked a `where` instantiation for the `bytes` parameter of the `memcpy` spec, and the surrounding loop had no invariant/Assertion chain to expose the source-prefix array segment and the allocated destination shape.
- **Fix**: Added the full predicate-first annotation chain (loop `Inv Assert`, pre/post-malloc `Assert`s, `memcpy` call with `/*@ where bytes = prefix_row_payload_14(str_l, i) */`, null-termination and pointer-store assertions) mirroring the staged spec `prefix_rows_state_14`, `prefix_row_payload_14`, `prefix_row_14`, and `prefix_rows_heap_14`.

## Issue 2: `proof_manual.v` was empty after symexec
- **Symptom**: symbolic execution produced the goal/proof_auto files but left `p014_all_prefixes_proof_manual.v` empty, so all manual VC obligations were `Admitted` in `proof_auto.v`.
- **Fix**: Filled `p014_all_prefixes_proof_manual.v` with real proofs for the seven entailment witnesses, the return witness, and the pure partial-solve obligations, using the spec lemmas from `deps/p014_all_prefixes.v` and standard array/segment tactics (`sep_apply_l_atomic`, `cancel`, `entailer!`, etc.).

## Final State
- `p014_all_prefixes_goal.v`, `p014_all_prefixes_proof_auto.v`, `p014_all_prefixes_proof_manual.v`, `p014_all_prefixes_goal_check.v` all compile in dependency order.
- `p014_all_prefixes_proof_manual.v` contains no `Admitted` and no forbidden lemmas.
- No contract/program mismatch detected.

Final Result: Success
