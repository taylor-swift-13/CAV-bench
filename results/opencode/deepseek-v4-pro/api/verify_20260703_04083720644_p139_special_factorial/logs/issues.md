# Issues: p139_special_factorial

## Issue 1: Missing loop invariant
- **Phenomenon**: symexec failed with "Lack of assertions in some paths for the loop"
- **Location**: `verify_20260703_04083720644_p139_special_factorial.c:29`
- **Root cause**: The `for` loop had no `Inv Assert` annotation
- **Resolution**: Added loop invariant expressing the mathematical relationship between C variables and Coq spec:
  - `1 <= i && i <= n + 1` (loop bounds)
  - `n == n@pre` (parameter preservation)
  - `n@pre <= 8` (overflow bound from precondition)
  - `fact == factorial(i - 1)` (factorial invariant)
  - `bfact == bfact_coq(i - 1)` (brazilian factorial invariant)

## Issue 2: Inv Assert placement
- **Phenomenon**: symexec error "Expected loop after loop invariant"
- **Root cause**: `Inv Assert` was placed between `for` header and body instead of before `for`
- **Resolution**: Moved `Inv Assert` annotation to precede the `for` keyword

## Issue 3: Missing n@pre <= 8 in loop invariant
- **Phenomenon**: Safety witness 4-5 overflow checks couldn't be proven because `n_pre <= 8` was not available in loop context
- **Root cause**: Loop invariant didn't carry the function precondition bound `n <= 8`
- **Resolution**: Added `n@pre <= 8` to the loop invariant, regenerated symexec output

## Issue 4: Cached .vo files caused stale witness definitions
- **Phenomenon**: `n_pre <= 8` appeared in goal.v but was missing from pre_process hypotheses
- **Root cause**: Old `.vo` files were cached; symexec regenerated goal.v but old .vo was still loaded
- **Resolution**: Removed all .vo/.glob files before recompilation

## Issue 5: compute/lia couldn't handle large number arithmetic
- **Phenomenon**: `compute; lia` and `nia` failed on large overflow bounds (e.g., `125411328000 * 40320 * 8 <= 9223372036854775807`)
- **Root cause**: `compute` and `nia` can't handle multiplications with large numbers
- **Resolution**: Used `cbv; intro; discriminate` for large constant bounds, `Z.mul_le_mono_nonneg` for chaining multiplication bounds

## Issue 6: repeat destruct doesn't substitute in remaining branches
- **Phenomenon**: `repeat destruct Hcases as [-> | Hcases]` only substituted `i` in first branch
- **Root cause**: Each `destruct` with `->` only substitutes in the current branch
- **Resolution**: Used explicit nested destruct: `destruct h as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]`
