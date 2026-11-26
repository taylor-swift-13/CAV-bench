# Issues for p082_prime_length

## Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!" at line 49
- **Fix**: Added `Inv Assert` before the for loop with the following properties:
  - `n == len` - connection between local variable and parameter
  - `str == str@pre` - string pointer unchanged
  - `2 <= n` - lower bound (from if-check)
  - `n <= 2147302921` - upper bound (from Require)
  - `2 <= i` - loop counter range
  - `(i-1)*(i-1) <= n` - bounds i for overflow safety
  - `forall k...` - no zero bytes in string
  - `prime_prefix(i, n)` - no divisors found in [2, i)
  - `CharArray::full(...)` - string memory permission

## Issue 2: Predicate syntax in Inv Assert
- **Symptom**: "bison: syntax error, unexpected PT_IDENT, expecting PT_STARSLASH" when using `prime_prefix i n` (space-separated arguments)
- **Fix**: Changed to `prime_prefix(i, n)` (parenthesized arguments)

## Issue 3: Extern Coq declaration format
- **Symptom**: Same syntax error with multi-line Extern Coq
- **Fix**: Split into separate `/*@ Extern Coq ... */` lines

## Issue 4: Safety witness bounds
- **Symptom**: safety_wit_4 needed `len <= 2147302921` and `(i-1)*(i-1) <= len` to prove `i*i <= INT_MAX`
- **Fix**: Added both to the loop invariant

## Issue 5: Return witness prime proof
- **Symptom**: return_wit_1 needed `2 <= len` to prove `prime_len len`
- **Fix**: Added `2 <= n` to invariant, which propagates to `2 <= len` via `n == len`

## Issue 6: Store value mismatch in entail_wit_1
- **Symptom**: After strlen, store `n|->retval` vs invariant `n|->len`; `retval = len` from where clause but cancel can't use pure equality
- **Fix**: Used `rewrite H0` (retval = len) before split_pure_spatial

## Issue 7: Local variable store encoding
- **Symptom**: `cancel` can't handle local variable store encoding (isvalidptr + range checks + store_4byte)
- **Fix**: Added `split_pures; cancel.` after the spatial cancel to handle the remaining store subgoal

## Issue 8: Zlength extraction
- **Symptom**: return_wit_1/2 needed `Zlength l = len` but it's not in premises
- **Fix**: Used `prop_apply CharArray.full_Zlength` + `Intros_p` + `rewrite Zlength_app/cons/nil` to extract `Zlength l = len`
