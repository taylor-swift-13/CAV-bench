## Issues

1. Initial symexec failed on [verify_20260705_02395126045_p085_add.c](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260705_02395126045_p085_add/verify_20260705_02395126045_p085_add.c:34) with:
   `Error: Lack of assertions in some paths for the loop!`
   Resolution: added a predicate-first `Inv Assert` for processed odd-index prefix progress and accumulator meaning:
   `0 <= i && i * 2 <= lst_size && s == sum_even_at_odd_upto(i, lv)`, while preserving `IntArray::full`.

2. After symexec, [p085_add_proof_manual.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_02395126045_p085_add/p085_add_proof_manual.v:1) needed real witness proofs for:
   - `p085_add_entail_wit_1`
   - `p085_add_entail_wit_2_1`
   - `p085_add_entail_wit_2_2`
   - `p085_add_return_wit_1`
   Resolution: proved them directly by unfolding `sum_even_at_odd_upto` / `problem_85_spec`, normalizing the odd-index arithmetic shape, and using the loop guard plus `lia`.

3. `goal_check` initially failed because [p085_add_proof_auto.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_02395126045_p085_add/p085_add_proof_auto.v:1) does not provide `proof_of_p085_add_safety_wit_14`, although [p085_add_goal.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_02395126045_p085_add/p085_add_goal.v:281) requires it.
   Resolution: added `proof_of_p085_add_safety_wit_14` to `p085_add_proof_manual.v`, using `add_int_range` from [deps/p085_add.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_02395126045_p085_add/deps/p085_add.v:42).

4. Final cleanup removed case-local `.aux` files under [verify_20260705_02395126045_p085_add](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260705_02395126045_p085_add).

## References Used

- [QCP_examples/QCP_demos_LLM/sum.c](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_LLM/sum.c:1)
- [SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v:22)
- [QCP_examples/QCP_demos_LLM/majorityElement.c](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_LLM/majorityElement.c:1)
- [SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v:1)
- [tutorial/T3-assertion-and-invariant.md](/home/yangfp/CAV/C/CAV-bench/QualifiedCProgramming/tutorial/T3-assertion-and-invariant.md:1)

Final Result: Success
