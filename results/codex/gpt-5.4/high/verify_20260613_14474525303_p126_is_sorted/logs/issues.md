Case: `p126_is_sorted`

1. Initial symexec failed with `Error: Lack of assertions in some paths for the loop!`.
2. Fixed by adding a loop `Inv Assert` to `verify_20260613_14474525303_p126_is_sorted.c` that preserves:
   - `lst == lst@pre`
   - `lst_size == lst_size@pre`
   - bounds on `i`
   - `sorted_no_triple_prefix(i, lv)`
   - `IntArray::full(lst, lst_size@pre, lv)`
3. After symexec refreshed the generated Coq files, `goal_check` failed because `p126_is_sorted_proof_manual.v` did not yet provide the required manual witness theorems.
4. Fixed by proving all required witness theorems directly in `p126_is_sorted_proof_manual.v`:
   - `p126_is_sorted_entail_wit_1`
   - `p126_is_sorted_entail_wit_2_1`
   - `p126_is_sorted_entail_wit_2_2`
   - `p126_is_sorted_entail_wit_2_3`
   - `p126_is_sorted_return_wit_1`
   - `p126_is_sorted_return_wit_2`
   - `p126_is_sorted_return_wit_3`
5. No contract/program mismatch blocker was found. The case closed after the required audit script succeeded.

References consulted within allowed scope:
- `SeparationLogic/examples/CAV/verify_20260613_14474525303_p126_is_sorted/deps/p126_is_sorted.v`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/LLM_bench/Algorithms/house_robber/house_robber.c`
- `SeparationLogic/examples/LLM_bench/Engineering/string/strcpy_proof_manual.v`

Final Result: Success
