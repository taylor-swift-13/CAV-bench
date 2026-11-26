## Issues

- Initial annotation round was too weak in the loop-body assert before `p = p * n`; `safety_wit_5` and `entail_wit_4` exposed that `1 <= x`, `x <= INT_MAX`, `1 <= n`, `n <= INT_MAX`, and `x * n <= INT_MAX` had been dropped. Fixed by restoring those pure facts in the body assert.
- The remaining manual VCs were all proofable. The main semantic proof work was:
  - `return_wit_3`: construct the witness `k = Z.to_nat count` from `p = x` and `sp_inv`.
  - `return_wit_2`: refute existence of a matching exponent using `sp_inv` for `k < count` and power monotonicity for `count <= k`.
  - `return_wit_1`: handle the `count = 100` exit branch by splitting on `n = 1` versus `n >= 2`, using `sp_inv` in the first case and the `INT_MAX` bound against `2 ^ 101` in the second.
- The scratch proof accepted by `coqtop -batch` still needed restructuring for `coqc`. The final fix was to reorder the entailment proofs so that pure premises are introduced before spatial splitting/cancellation, and to rewrite the contradiction steps in the negative-return witnesses so they match Coq's expected goal shape.

## References Used

- `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_proof_manual.v`
- `SeparationLogic/examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum_proof_manual.v`
- `tutorial/T3-assertion-and-invariant.md`

## Result

- Required audit script `run_audit.sh` returned `0`.

Final Result: Success
