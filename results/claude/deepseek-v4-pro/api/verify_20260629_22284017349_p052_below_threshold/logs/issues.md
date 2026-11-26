# Issues

## Issue 1: `Inv Assert` vs `Inv` syntax
- **Symptom**: symexec failed with bison syntax error when using `/*@ Inv Assert ... */`
- **Root cause**: The `Inv Assert` annotation syntax caused the parser to expect C expressions for logical variables like `input_l`
- **Fix**: Changed to `/*@ Inv ... */` which correctly handles logical variables in the assertion context

## Issue 2: `forall` syntax in annotations
- **Symptom**: symexec failed with "unexpected PT_IDENT, expecting PT_RPAREN or PT_COLON" for `(forall j, ...)`
- **Root cause**: QCP annotation syntax requires typed binders `(forall (j: Z), ...)` and uses `=>` instead of `->`
- **Fix**: Used `(forall (j: Z), (0 <= j && j < i) => input_l[j] < t)`

## Issue 3: List element access syntax
- **Symptom**: symexec failed with "Expected C expression" when using `Znth j input_l 0`
- **Root cause**: The `Znth` function is a Coq-level function, not available in C annotation syntax
- **Fix**: Used `input_l[j]` syntax for list element access in annotations

## Issue 4: Missing `t == t@pre` in loop invariant
- **Symptom**: VC used `t` (current loop value) in forall premise but goal used `t_pre` (pre-state value)
- **Root cause**: Without `t == t@pre` in the invariant, the symexec couldn't connect current `t` with pre-state `t_pre`
- **Fix**: Added `t == t@pre` to the loop invariant

## Issue 5: `split` tactic failure on `problem_52_spec`
- **Symptom**: `split` and `apply conj` failed with "No product even after head-reduction" on `problem_52_spec` goals
- **Root cause**: The `<->` in `problem_52_spec` is the standard Coq `iff`, which is defined as `(A -> B) /\ (B -> A)`. The `split` tactic works on `/\` goals, but some interaction with the separation logic imports caused it to fail. Using `apply conj` directly worked instead.
- **Fix**: Used `apply conj` instead of `split` to decompose the `<->` goal

## Issue 6: Stale `.vo` files causing premise index confusion
- **Symptom**: Premise indices (H, H0, H1, etc.) changed between symexec runs, causing `apply H3` to fail
- **Root cause**: Old `.vo` files from previous symexec runs were cached and used instead of fresh compilation from regenerated `.v` files
- **Fix**: Deleted all stale `.vo` files before recompiling
