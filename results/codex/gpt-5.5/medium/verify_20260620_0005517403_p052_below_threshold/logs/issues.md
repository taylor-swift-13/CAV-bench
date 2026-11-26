# Issues

## Resolved

- Initial symexec failed at `verify_20260620_0005517403_p052_below_threshold.c:31:4` with `Lack of assertions in some paths for the loop`.
  - Cause: the `for` loop had no invariant.
  - Fix: added a predicate-first invariant preserving `IntArray::full`, pre-state bindings, bounds, and the processed-prefix fact `forall k, 0 <= k < i -> input_l[k] < t`.

- Generated manual obligations were not initially present in `p052_below_threshold_proof_manual.v`.
  - Cause: symexec created an empty manual file while `p052_below_threshold_goal.v` required proofs for `p052_below_threshold_entail_wit_2`, `p052_below_threshold_return_wit_1`, and `p052_below_threshold_return_wit_2`.
  - Fix: added real witness proofs. The return proofs unfold `problem_52_spec` and use the `IntArray.full_Zlength` fact to connect `l_size` with `Zlength input_l`.

- First `proof_manual` compile attempt failed with a local proof-script name conflict: `H is already used`.
  - Fix: renamed the local intro in `proof_of_p052_below_threshold_return_wit_2`.

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

## Final Status

- Symexec reaches the end of `p052_below_threshold`.
- Dependency, goal, proof_auto, proof_manual, and goal_check compile in the required order.
- `p052_below_threshold_proof_manual.v` contains only the three witness lemmas and has no `Admitted` or `Axiom`.
