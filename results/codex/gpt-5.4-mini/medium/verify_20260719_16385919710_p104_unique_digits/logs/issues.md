# Issues

## 2026-07-19 p104_unique_digits

- Symexec initially failed on the `has_only_odd_digits_int` loop with `Lack of assertions in some paths for the loop` at line 79.
- I added a loop invariant using `odd_digit_scan_state`, the array prefix facts for `p104_unique_digits`, and the `out` struct field ownership facts. Symexec then completed.
- The exact prompt `coqc` command for `p104_unique_digits_goal.v` failed to resolve `Require Import p104_unique_digits`. A working compile required adding `-I examples/CAV/verify_20260719_16385919710_p104_unique_digits/deps` alongside the prompt flags. The same include path was needed for `p104_unique_digits_proof_auto.v` and `p104_unique_digits_goal_check.v`.
- `p104_unique_digits_proof_manual.v` remained empty after symexec (`Warning: manual proof file not updated. file open failed or file already exists.`).
- The generated manual VC `has_only_odd_digits_int_return_wit_1` is not provable as printed: the goal has `value_pre` and `value` unconstrained relative to each other, so the conclusion `only_odd_digits value_pre` does not follow from the stated premises. A concrete counterexample is `value_pre = 12`, `value = 1`, `num = 0`, `u = 1`, which satisfies the premises but falsifies the left disjunct and does not satisfy the right disjunct.
- I tried strengthening the C annotation with `value == value@pre` as both an invariant and a `by local` fact, but the regenerated witness text did not change.
- Current status: blocked on a generated VC bridge gap in `has_only_odd_digits_int_return_wit_1`. The proof obligations cannot be completed without revisiting the annotation/formalization that connects the scan state to the original input value.
