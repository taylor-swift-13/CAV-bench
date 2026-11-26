Case: `p126_is_sorted`

Issue 1: initial symexec failed with `Lack of assertions in some paths for the loop!` at the `for` loop.
Resolution: added a single loop invariant before the `for`:
- preserves `lst == lst@pre`, `lst_size == lst_size@pre`
- keeps the read-only array frame `IntArray::full(lst, lst_size, lv)`
- tracks processed-prefix correctness with `sorted_no_triple_prefix(i, lv)`

Issue 2: after successful symexec, `p126_is_sorted_proof_manual.v` was still empty and the manual obligations had to be filled by hand.
Resolution: proved these six witnesses in `p126_is_sorted_proof_manual.v`:
- `p126_is_sorted_entail_wit_1`
- `p126_is_sorted_entail_wit_2_1`
- `p126_is_sorted_entail_wit_2_2`
- `p126_is_sorted_entail_wit_2_3`
- `p126_is_sorted_return_wit_1`
- `p126_is_sorted_return_wit_2`
- `p126_is_sorted_return_wit_3`

Proof notes:
- the entailment witnesses are pure prefix-extension proofs for `sorted_no_triple_prefix`
- the `return 1` witness proves `problem_126_spec lv true` from `i = lst_size_pre = Zlength lv`
- the two `return 0` witnesses refute full-prefix correctness using either a descending adjacent pair or a triple duplicate at index `i`

Reference files consulted:
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/sortArray2_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_human/sortArray_proof_manual.v`
- `tutorial/T3-assertion-and-invariant.md`
- `tutorial/T4-symbolic-execution.md`

Final review:
- `p126_is_sorted_proof_manual.v` has no `Admitted` and no extra `Axiom`
- generated files were refreshed by symexec and compile through `p126_is_sorted_goal_check.v`
- case `.aux` files were removed

Final Result: Success
