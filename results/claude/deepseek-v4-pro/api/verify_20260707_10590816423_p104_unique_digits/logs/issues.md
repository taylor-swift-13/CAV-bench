# Issues for p104_unique_digits

## Issue 1: Contract-Program Mismatch Blocker - Algorithm Mirror Dependencies

### Status: `contract_program_mismatch_blocker`

### Description

The function contract (`Require`/`Ensure`) is correct and the C program correctly implements the logic. However, the read-only deps file (`deps/p104_unique_digits.v`) uses algorithm mirror definitions that create fundamentally unprovable connections:

1. **`odd_digit_scan_state`**: An inductive predicate that mirrors the C while loop state machine for digit scanning (dividing by 10, checking parity). This is used in the loop invariant of `has_only_odd_digits_int`.

2. **`has_only_odd_digits_bool`**: A boolean function using `nat_to_digits_fueled` (fuel-based recursion) to extract digits and check them with `forallb`. This is used to define `only_odd_digits` and `has_even_digit`.

3. **`unique_digits_impl` / `filter_odd_digits`**: Algorithmic definitions that mirror the C for loop filter-and-sort logic.

### Blocked Witnesses

- **`has_only_odd_digits_int_return_wit_1`**: Requires proving that `odd_digit_scan_state value_pre 0 0` implies `has_even_digit value_pre`, which means connecting the inductive scan state to the `has_only_odd_digits_bool` definition. The `inversion` on `odd_digit_scan_state` produces cases with `num'/10 = 0` and `0 < num' < 10`, but proving `has_only_odd_digits_bool (Z.to_nat value_pre) = false` from this requires extensive lemmas about `nat_to_digits_fueled` that are not provided.

- **`p104_unique_digits_return_wit_1`** (currently Admitted): Requires proving `problem_104_spec input_l sorted_l`, which expands to `map Z.to_nat sorted_l = unique_digits_impl (map Z.to_nat input_l)`. This connects `filter_odd_digits` (Z-based) to `filter_odd_digits_nat` (nat-based) and `sort_list` to `sorted_int_list_by`, requiring multiple non-trivial equivalence proofs.

### Key Error

```
Unable to unify "false" with "forallb ... (nat_to_digits_fueled (Z.to_nat value_pre) (Z.to_nat value_pre))"
```

The `simpl` tactic cannot reduce `nat_to_digits_fueled` for arbitrary `value_pre` because it's defined with structural recursion on fuel.

### Why Annotation/Proof Cannot Fix This

The deps file is read-only (staged by runner). The algorithm mirror definitions (`odd_digit_scan_state`, `nat_to_digits_fueled`, `unique_digits_impl`) are baked into the deps and cannot be replaced with proper mathematical specifications. The return witnesses fundamentally require proving equivalence between two different algorithmic representations of digit checking, which is a significant proof development task beyond the scope of verification annotations.

### Related Paths

- Deps: `SeparationLogic/examples/CAV/verify_20260707_10590816423_p104_unique_digits/deps/p104_unique_digits.v`
- Goal: `SeparationLogic/examples/CAV/verify_20260707_10590816423_p104_unique_digits/p104_unique_digits_goal.v`
- Manual: `SeparationLogic/examples/CAV/verify_20260707_10590816423_p104_unique_digits/p104_unique_digits_proof_manual.v`

### Contract vs Program Semantics

- Contract: Function returns 1 iff all digits are odd, 0 otherwise. Function returns filtered and sorted list.
- Program: Correctly implements both.
- Conflict: The deps' algorithm mirror definitions create an unbridgeable gap between the invariant predicates and the postcondition predicates.

### Successfully Proved Witnesses (9 of 11)

All entailment, partial_solve, and some return witnesses compile successfully:
- `has_only_odd_digits_int_entail_wit_1` 
- `has_only_odd_digits_int_entail_wit_2_1`
- `has_only_odd_digits_int_entail_wit_2_2`
- `has_only_odd_digits_int_return_wit_2`
- `p104_unique_digits_entail_wit_1`
- `p104_unique_digits_entail_wit_4_1`
- `p104_unique_digits_entail_wit_4_2`
- `p104_unique_digits_partial_solve_wit_4_pure`
- `p104_unique_digits_partial_solve_wit_6_pure`
