# Issues Log

## Issue 1: QCP symexec cannot find program variables declared at function top level but assigned in nested for loops

- **Symptom**: `fatal error: cannot find the program variable j(334) in assertion` when running symexec on the annotated C with nested `for` loops using top-level declarations (`int i; int j; int k;`).
- **Root cause**: QCP's symbolic execution does not create store entries for local variables at declaration time. It only creates them upon assignment. For the outermost `for (i = 0; ...)`, QCP handles the initialization before checking the invariant. But for inner loops `for (j = i + 1; ...)`, the variable `j` has never been assigned, so QCP cannot process the `for` loop.
- **Fix**: Added `undef_data_at(&j)` and `undef_data_at(&k)` to the outer loop's `Inv Assert` spatial resources. This makes `j` and `k` available in the store inside the loop body, allowing QCP to process the inner `for` loops.
- **Key discovery**: Tested with multiple variations to confirm that QCP requires variables to be in the spatial store before they can be used in `for` loop initializations inside loop bodies.

## Issue 2: Spatial resource transition from defined to undefined (|-> v to |->_)

- **Symptom**: `Error: The term ... has type ... |-- EX x : _, ?Q x while it is expected to have type ... |-- ... |->_` when trying to prove entail_wit_4 and entail_wit_6.
- **Root cause**: `|->_` is `undef_store_int` (undefined store), not an existential. The `Exists` tactic creates `EX x, Q x` which is different.
- **Fix**: Used the lemma `store_int_undef_store_int` from `StoreAux.v` which proves `(x # Int |->v) |-- (x # Int |->_)`.

## Issue 3: pre_process unfolds definitions and variable name conflicts

- **Symptom**: `No matching clauses for match` when trying to match on `scanned_i`, `scanned_j`, or `scanned_k` hypotheses. Also, variable name conflicts with separation logic framework variables (`p : model`).
- **Root cause**: `pre_process` unfolds some definitions. Variable names `p`, `q` from `intros` clash with separation logic's `p : model` and `q : assertion`.
- **Fix**: Used `assert ... by (first [ assumption | match goal with ... end ])` to robustly find hypotheses. Changed `intros p q r` to `intros a b c` to avoid name conflicts.

## Issue 4: Missing case analysis in return_wit_1

- **Symptom**: The original proof only handled 5 out of 6 possible orderings of three distinct indices.
- **Fix**: Added case analysis for `c < a < b` ordering using `z_trichotomy a c` within the `a < b` and `c < b` branch.

## Final Resolution

All 10 manual proof obligations discharged with real proofs:
- safety_wit_6, safety_wit_7: INT range safety via `triple_sum_int_range`
- entail_wit_1, 2, 3: Vacuous initialization of scanned predicates
- entail_wit_4, 5, 6: Loop step preservation combining scanned predicates
- return_wit_1: No triple sums to zero → problem_40_spec false
- return_wit_2: Triple found → problem_40_spec true
