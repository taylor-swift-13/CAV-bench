# Issues

## Resolved

- Initial annotation lacked the key scan invariant after sorting. Added checked assertions and an invariant carrying `next_smallest_sorted_bridge(input_l, sorted_l, lst_size)` and `no_distinct_prefix(i, sorted_l)`.
- First proving round exposed an annotation gap in `p090_next_smallest_partial_solve_wit_1_pure`: the state before `sort_int_array` did not carry `lst != 0`, although the function precondition provides it when `lst_size > 1`. Fixed by adding `lst != 0` to the pre-sort assertion after the `lst_size <= 1` branch.
- After the non-null annotation fix, symexec refreshed `proof_auto` to cover the old partial-solve pure witness. The final manual proof removes that stale manual lemma and proves the remaining eight obligations.

## Reference Material Used

- QCP official skills and docs requested in the runner prompt.
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/QCP_demos_LLM/sortArray2.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`

## Final Status

- Symexec completed to the end of `p090_next_smallest`.
- Dependency-ordered `coqc` passed for staged dep, goal, proof_auto, proof_manual, and goal_check.
- `p090_next_smallest_proof_manual.v` contains only witness proofs, with no `Admitted`, no extra `Axiom`, and no top-level helper definitions.
