# Issues

- Symexec initially produced no target Coq files because the loop lacked a semantic invariant. Added a loop `Inv Assert` preserving the input array, allocation result, index bounds, and prefix sum/product semantics via `prefix_sum` and `prefix_product`.
- Manual VCs for arithmetic safety and loop preservation required exposing array length from `IntArray.full_Zlength` and rewriting prefix definitions over `sublist_split`, `sublist_single`, and `fold_left_app`.
- Return VC initially lacked stable original pointer/size facts after the loop. Replaced invariant bridges from `numbers@pre`/`numbers_size@pre` with contract ghost variables `numbers0`/`numbers_size0`, then reran symexec and updated manual proofs.
- Return spatial proof required unfolding the length-2 `IntArray.full` and normalizing pointer arithmetic (`out + 0`, `out + 4`) to cancel the two stored result cells.

Related examples read:
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

Resolution: required audit script returned success after regenerated goals and completed `p008_sum_product_proof_manual.v` with no `Admitted`/`admit`/`Abort`/new `Axiom`.
