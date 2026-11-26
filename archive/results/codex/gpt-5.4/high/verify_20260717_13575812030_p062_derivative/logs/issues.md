# Issues

- Initial state: the active case had the staged C file and bare dep spec, but no generated `p062_derivative_{goal,proof_auto,proof_manual,goal_check}.v` files yet.
- Annotation fix: added a single loop invariant to `QCP_examples/CAV/verify_20260717_13575812030_p062_derivative/verify_20260717_13575812030_p062_derivative.c` tracking:
  - immutable source array ownership with `IntArray::full(xs@pre, xs_size@pre, input)`
  - written output prefix with `IntArray::seg(out@pre, 0, i - 1, prefix)`
  - unwritten suffix with `IntArray::undef_seg(out@pre, i - 1, xs_size@pre - 1)`
  - semantic progress via `problem_62_prefix_z(input, i, prefix)`
- Symexec result: the prescribed `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260717_13575812030_p062_derivative/verify_20260717_13575812030_p062_derivative.c --no-exec-info` completed successfully after that invariant was added.
- Proof fix: replaced all `Admitted.` and `Abort.` placeholders in `SeparationLogic/examples/CAV/verify_20260717_13575812030_p062_derivative/p062_derivative_proof_manual.v` with concrete proofs for:
  - `proof_of_derivative_safety_wit_4_split_goal_1`
  - `proof_of_derivative_safety_wit_4_split_goal_2`
  - `proof_of_derivative_safety_wit_4`
  - `proof_of_derivative_entail_wit_1`
  - `proof_of_derivative_entail_wit_2`
  - `proof_of_derivative_return_wit_1_split_goal_1`
  - `proof_of_derivative_return_wit_1_split_goal_2`
  - `proof_of_derivative_return_wit_1`
- Reference files read from the allowed official scope:
  - `QCP_examples/QCP_demos_LLM/array_cases.c`
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- Final evidence:
  - `coqc -v` reported `The Coq Proof Assistant, version 8.20.1`
  - no `Admitted.` or `Abort.` remain in `p062_derivative_proof_manual.v`
  - ordered staged `coqc` checks for dep, goal, proof_auto, proof_manual, and goal_check all succeeded

Final Result: Success
