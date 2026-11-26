## Issues

- Initial audit failed in symexec with `Lack of assertions in some paths for the loop!` at `verify_20260615_18204427663_p126_is_sorted.c:40`.
- Fix: added a loop `Inv Assert` that keeps `IntArray::full(lst, lst_size@pre, lv)` plus the prefix semantic fact `sorted_no_triple_prefix(i, lv)`.
- After symexec passed, `goal_check` failed because `proof_manual.v` was empty and missing witness proofs.
- Fix: added manual proofs for:
  - `proof_of_p126_is_sorted_entail_wit_1`
  - `proof_of_p126_is_sorted_entail_wit_2_1`
  - `proof_of_p126_is_sorted_entail_wit_2_2`
  - `proof_of_p126_is_sorted_entail_wit_2_3`
  - `proof_of_p126_is_sorted_return_wit_1`
  - `proof_of_p126_is_sorted_return_wit_2`
  - `proof_of_p126_is_sorted_return_wit_3`
- Cleanup:
  - removed generated `.aux` files
  - `logs/.tmp` still contains tool-owned `codex-bwrap`/`.codex` mount artifacts that could not be removed because the directory is busy
- References consulted:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_LLM/array_cases.c`
  - `SeparationLogic/examples/CAV/verify_20260615_15144823131_p055_fib/p055_fib_proof_manual.v`

Final Result: Success
