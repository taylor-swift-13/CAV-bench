# Issues Log

## Case: p104_unique_digits

### Issue 1: Missing loop invariants (symexec failure)
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!" at line 79 (while loop in `has_only_odd_digits_int`) and would also fail for the for loop in `p104_unique_digits`.
- **Root cause**: Neither loop had `Inv Assert` annotations.
- **Fix**: Added `Inv Assert` to both loops:
  - While loop: invariant tracks `odd_digit_scan_state(value, num, u)`, `u == 0 || u == 1`, `0 <= num`, `value == value@pre`, `0 < value`.
  - For loop: invariant tracks `unique_digits_prefix(input_l, i, output_l)`, array segments, struct fields, and loop bounds.

### Issue 2: `input_l@pre` syntax error
- **Symptom**: symexec failed with "Expected C expression" when parsing the for loop invariant.
- **Root cause**: `input_l` is a `With` variable (logical), not a C variable. `@pre` syntax only applies to C parameters.
- **Fix**: Removed `input_l == input_l@pre` from the invariant.

### Issue 3: Array write bounds (Assign Exec fail)
- **Symptom**: symexec failed with "Assign Exec fail" at `data[output_size] = current`.
- **Root cause**: Invariant had `output_size <= x_size` but not `output_size <= i`, so symexec couldn't derive `output_size < x_size` for the array write (needed `output_size <= i` with loop condition `i < x_size`).
- **Fix**: Changed `output_size <= x_size` to `output_size <= i` in the invariant.

### Issue 4: Missing `x_size < INT_MAX` in invariant
- **Symptom**: After initial symexec success, the `p104_unique_digits_partial_solve_wit_6_pure` witness required `x_size_pre < INT_MAX` which was not in the loop invariant.
- **Root cause**: The sort_int_array precondition needs `size < INT_MAX`, but the loop invariant didn't carry this fact forward.
- **Fix**: Added `0 <= x_size && x_size < INT_MAX` to the for loop invariant. This also made `partial_solve_wit_6_pure` auto-provable, reducing manual obligations from 12 to 11.

### Issue 5: `num > 0` vs `0 < num` in Coq
- **Symptom**: `assumption` tactic failed for `0 < num` subgoal in `odd_scan_even_quot` / `odd_scan_odd_quot` application.
- **Root cause**: In Coq's ZArith, `num > 0` is `Z.gt num 0` while `0 < num` is `Z.lt 0 num` — different terms, not unifiable by `assumption`.
- **Fix**: Used `lia` instead of `assumption` for the `0 < num` premise.

### Issue 6: `Zlength` simplification
- **Symptom**: `lia` failed to prove `output_size + 1 = Zlength(output_l_2 ++ [Znth i input_l 0])` because `simpl` didn't reduce `Zlength` of a cons list.
- **Fix**: Used `rewrite Zlength_cons, Zlength_nil` to reduce `Zlength(a :: nil)` to `0 + 1` before `lia`.

### Issue 7: `apply` couldn't infer variable `u`
- **Symptom**: `apply has_even_digit_done with (num := num)` failed with "Unable to find an instance for the variable u".
- **Root cause**: The goal `has_even_digit value_pre` doesn't mention `u`, so Coq couldn't infer it.
- **Fix**: Added explicit `(u := u)` to `apply ... with`.

### Reference cases consulted
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — predicate-first annotation style with `Inv Assert` and `exists`.
- `QCP_examples/QCP_demos_LLM/sortArray3.c` — nested loop invariants with array segments.
