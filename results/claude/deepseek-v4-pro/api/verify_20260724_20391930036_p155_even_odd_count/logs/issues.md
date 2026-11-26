# Issues

## contract_program_mismatch_blocker: digit_count_state loop invariant too weak for safety VCs

### Phenomenon
The safety witnesses `proof_of_p155_even_odd_count_safety_wit_11` and `_13` are unprovable. These VCs check integer overflow for `n1 += 1` and `n2 += 1` inside the loop body.

### Location
- Goal file: `p155_even_odd_count_goal.v`, lines 240-310 (witnesses 11 and 13)
- Deps file: `deps/p155_even_odd_count.v`, lines 78-85 (`digit_count_state` definition)

### Key error
After `pre_process`, the remaining goal for safety_wit_11 is:
```
n1 + 1 <= Int.max_signed  (i.e., n1 + 1 <= 2147483647)
```
with hypotheses:
- `H2: 0 <= n1`
- `H4: digit_count_state num w n2 n1`
- `valid_store_int` gives `Int.min_signed <= num <= Int.max_signed`

From `digit_count_state(num, w, n2, n1)`:
- `n1 + n2 + Zlength(c_digits_fuel fuel w) <= Z.abs num + 1`
- Therefore `n1 <= Z.abs num + 1`

From `valid_store_int`:
- `-2147483648 <= num <= 2147483647`
- `Z.abs num <= 2147483648` (worst case: `num = -2147483648`)

So `n1 + 1 <= Z.abs num + 2 <= 2147483650`, but the goal requires `n1 + 1 <= 2147483647`.

The function precondition `Zabs(num) + 1 < INT_MAX` (giving `Z.abs num <= 2147483645`) would close this gap, but it is NOT available in the loop body VC pre-condition.

### Why this is a contract_program_mismatch_blocker
The `digit_count_state` loop invariant is defined in the read-only deps file. It does not include the function precondition bound `Zabs(num) + 1 < INT_MAX`. Consequently, the safety VCs inside the loop are unprovable because:
1. The loop invariant is the only source of facts inside the loop body
2. The function precondition is consumed when establishing the loop invariant (via entail_wit_1_1/1_2) and is not threaded through
3. `valid_store_int` provides non-strict bounds (`<=`) that are insufficient

### Contract vs program semantics
The Contract (`Require/Ensure`) is correct: `Zabs(num) + 1 < INT_MAX` ensures no overflow in the digit counting loop. The program correctly counts digits. The conflict is in the verification annotation spec (`digit_count_state`), which is too weak to carry the necessary bound through the loop.

### Why annotation/proof cannot fix this
- The `digit_count_state` is defined in the read-only deps file
- The loop invariant can only reference `digit_count_state` (it's an `Extern Coq` predicate)
- No annotation can add the function precondition to the loop body VC pre-condition
- The function precondition is not part of the loop invariant by design

### Required action
Return to Contract/user decision. The `digit_count_state` definition in the deps file needs to be strengthened to include the bound `n1 + n2 + Zlength(...) < INT_MAX` or equivalently `Zabs(num) + 1 < INT_MAX` as part of the predicate.

### Additional issues
- The entailment witnesses (`entail_wit_1_1`, `_1_2`, `_2_1`, `_2_2`) and return witness (`return_wit_1`) also require non-trivial proof work connecting `count_result_c`/`c_digits_fuel` to `even_odd_count_impl`/`to_digits` (two different implementations of digit counting defined in the deps). These proofs are feasible but require substantial lemma development.