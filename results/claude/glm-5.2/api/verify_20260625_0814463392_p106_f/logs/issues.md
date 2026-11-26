# Issues Log

## Issue 1: Missing `n@pre == n0` in invariant
- **Symptom**: Return witness `p106_f_return_wit_1` required `output_size = n0`, but the invariant only had `n == n@pre` (trivially true since `n` is unmodified). The connection `n@pre == n0` was missing.
- **Root cause**: The function spec uses `With (n0: Z)` and `n == n0`, but the invariant didn't carry the `n@pre == n0` bridge to the `With` variable.
- **Fix**: Added `n@pre == n0` to the loop invariant in the C annotation, then re-ran symexec.
- **Key files**: `verify_20260625_0814463392_p106_f.c` (annotation), `p106_f_goal.v` (generated)

## Issue 2: Z.rem vs Z.modulo for `%` operator
- **Symptom**: `assumption` failed to find hypothesis `Z.modulo (i+1) 2 = 0` when proving `Z.even (i+1) = true`.
- **Root cause**: QCP's `%` notation translates to `Z.rem` (not `Z.modulo`). Using `Zmod_even` (which is about `Z.modulo`) didn't match.
- **Fix**: Used `Zquot.Zeven_rem` (`Z.even a = (Z.rem a 2 =? 0)`) and `Z.eqb_eq`/`Z.eqb_neq` to connect `Z.rem` results to `Z.even`.
- **Key lemmas**: `Zquot.Zeven_rem`, `Z.eqb_eq`, `Z.eqb_neq`

## Issue 3: match goal with local variables
- **Symptom**: `all: first [...]` failed with "The reference s/i/l_prefix_2 was not found in the current environment."
- **Root cause**: `all:` evaluates tactics in a context where proof-local variables may not be directly accessible.
- **Fix**: Used `+` bullets to handle each subgoal individually (where local variables are accessible), and `match goal with H : ?var = ...` (using `?` pattern variables) instead of literal variable names.

## Issue 4: `lia` can't prove equality of non-linear terms
- **Symptom**: After rewriting, `lia` couldn't close goals like `triangular(i+1) = triangular(i+1)`.
- **Fix**: Used `reflexivity` for equality goals (in entail witnesses) and `lia` for inequality goals (in safety witnesses).

## Issue 5: Stale .vo files in other workspace
- **Symptom**: coqc failed with "Required library p106_f matches several files in path".
- **Root cause**: Another workspace (`proof_20260625_0814456193_p106_f`) had stale compiled `.vo` files.
- **Fix**: Removed stale `.vo/.glob/.vok/.vos` files from the other workspace's deps directory.

## Issue 6: `split_pures` behavior
- **Symptom**: `split_pures` was expected to create exactly 2 subgoals (for the post-condition `&&`), but the `first [sp | complex]` approach failed because `sp` couldn't close post-condition subgoals.
- **Fix**: Used `split_pures; dump_pre_spatial; try assumption; try lia` to close simple goals first, then `+` bullets for complex goals.

## Reference examples consulted
- `QCP_examples/QCP_demos_LLM/array_cases.c` — array seg/undef_seg patterns
- `QCP_examples/QCP_demos_LLM/array_cases_proof_manual.v` — proof structure with IntArray lemmas
- `QCP_examples/QCP_demos_LLM/sortArray.c` — invariant with With variables
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — With variables in invariant

## Final status
All 6 manual proof obligations discharged with real proofs:
- `safety_wit_4`: overflow check for `s + (i+1)` (triangular recurrence + f_seq_int_range)
- `safety_wit_7`: overflow check for `p * (i+1)` (factorial recurrence + f_seq_int_range)
- `entail_wit_1`: loop initialization (undef_full → seg + undef_seg)
- `entail_wit_2_1`: loop step even branch (triangular/factorial succ + sublist_f_seq_step + Z.even)
- `entail_wit_2_2`: loop step odd branch (triangular/factorial succ + sublist_f_seq_step + Z.odd)
- `return_wit_1`: return (sublist_self + seg_to_full)
