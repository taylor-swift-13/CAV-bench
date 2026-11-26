# Issues Log: p029_filter_by_prefix

## Issue 1: Initial symexec failed at `strncmp` precondition

- **Location**: `QCP_examples/CAV/verify_20260627_191602685_p029_filter_by_prefix/verify_20260627_191602685_p029_filter_by_prefix.c:77`
- **Symptom**: `fatal error: Cannot derive the precondition of function strncmp for spec (null)`
- **Root cause**: The original C file had no loop invariant or intermediate assertions. The `strncmp` call requires `store_string(cur, str1)` and `store_string(prefix, str2)`, but the symbolic state only held `CharPtrArray2::full(strings, strings_size, rows)` for the input array. There was no assertion bridging the `char**` element `cur = strings[i]` to a `store_string` resource on `cur`.
- **Fix**: Added a full `Inv Assert` for the loop and explicit `Assert` blocks before/after `cur = strings[i]`, before/after `strncmp`, and in both branches of the `if (cmp == 0)`. The assertions use `CharPtrArray2::missing_i` to extract the i-th row pointer `row_ptr` together with `store_string(row_ptr, row_payload_z_29(Znth(i, rows, nil)))`, and relate `cur == row_ptr`. The loop invariant uses `filter_prefix_state_29` to track the accumulated output rows/pointers.
- **Reference case**: `QCP_examples/CAV/verify_20260623_dlc_p029_filter_by_prefix/verify_20260623_dlc_p029_filter_by_prefix.c` and its generated artifacts (same spec deps, same C implementation).

## Issue 2: `proof_manual.v` was empty after symexec

- **Symptom**: After the first successful symexec, `p029_filter_by_prefix_proof_manual.v` remained 0 bytes with message `Warning: manual proof file not updated. file open failed or file already exists.`
- **Root cause**: The runner staging created an empty placeholder `proof_manual.v`; symexec does not overwrite an existing manual file.
- **Fix**: Populated `p029_filter_by_prefix_proof_manual.v` with the manual witness proofs, adapting the import path from the reference case to the current workspace (`SimpleC.EE.CAV.verify_20260627_191602685_p029_filter_by_prefix`).

## Issue 3: Need to adapt proof imports to current logic path

- **Symptom**: Direct copy of reference proof manual would import `SimpleC.EE.CAV.verify_20260623_dlc_p029_filter_by_prefix`.
- **Fix**: Rewrote the two `From SimpleC.EE.CAV.... Require Import ...` lines to point at the current workspace module.

## Final state

- `verify_20260627_191602685_p029_filter_by_prefix.c` annotated and symexec succeeds.
- `p029_filter_by_prefix_goal.v`, `p029_filter_by_prefix_proof_auto.v`, `p029_filter_by_prefix_proof_manual.v`, `p029_filter_by_prefix_goal_check.v` all compile in dependency order.
- No `Admitted.` or extra `Axiom` in `proof_manual.v`.
- Forbidden lemma scan on `proof_manual.v` returned no hits.
- `.aux` files cleaned from the case directory; `.tmp` directories empty.
