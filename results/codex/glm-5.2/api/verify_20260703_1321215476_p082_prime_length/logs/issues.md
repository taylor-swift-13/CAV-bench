# Issues Log — p082_prime_length

## Case Summary
- **Input C**: `p082_prime_length.c` — trial-division primality test on string length
- **Proof mode**: direct proof
- **Target function**: `p082_prime_length`

## Issue 1: Missing loop invariant
- **Symptom**: The staged C file had function-level `Require`/`Ensure` specs and `Extern Coq` declarations for `prime_prefix`, `prime_len`, `problem_82_spec`, but no `Inv Assert` on the trial-division loop.
- **Root cause**: The loop `for (i = 2; i * i <= n; i++) { if (n % i == 0) return 0; }` requires an invariant connecting the "no divisor found so far" property to the final primality conclusion.
- **Fix**: Added `Inv Assert` with `prime_prefix(i, n)` (no divisor in [2, i)), overflow bound `i <= 46340` (ensures `i*i` fits in `int`), `2 <= n`, `n == len`, `Zlength(l) == len`, memory and no-null-chars preservation.

## Issue 2: Missing `Zlength(l) == len` in invariant
- **Symptom**: First symexec run generated return VCs where `problem_82_spec l 1` (which uses `Zlength l`) could not be connected to the loop's `len` variable.
- **Root cause**: The invariant lacked `Zlength(l) == len`, so the return witnesses for `return 1` and `return 0` (inside loop) had no bridge between `Zlength l` and `len`.
- **Fix**: Added `Zlength(l) == len` to the `Inv Assert`, re-ran symexec. All return VCs then had the needed equality.

## Issue 3: `cancel` tactic with combined `**` expression
- **Symptom**: `cancel (CharArray.full ... ** (&("n")) # Int |-> len)` failed with "failed to find the specified predicate on either side".
- **Root cause**: `cancel` requires individual predicates, not combined `**` expressions.
- **Fix**: Split into two separate `cancel` calls: first `cancel (CharArray.full ...)`, then `cancel ((&("n")) # Int |-> len)`.

## Reference examples consulted
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — `Inv Assert` pattern with `exists` and `@pre` bridging
- `QCP_examples/QCP_demos_LLM/sum.c` — arithmetic loop invariant with `sublist` and `IntArray::full`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md` — `pre_process`, `split_pure_spatial`, `cancel`, `dump_pre_spatial` tactic reference
