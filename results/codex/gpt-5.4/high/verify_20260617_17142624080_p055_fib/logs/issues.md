## Issues

- Symexec initially failed with `Lack of assertions in some paths for the loop!` at `verify_20260617_17142624080_p055_fib.c:30`.
  Resolution: added a loop invariant that keeps the rolling Fibonacci state as `a == fib_seq(i - 2)` and `b == fib_seq(i - 1)`, plus a bridge `Assert` after `c = a + b`.

- Symexec then failed with `cannot find the program variable c in assertion` at `verify_20260617_17142624080_p055_fib.c:39`.
  Resolution: carried the live local resource for `c` through the loop invariant with `has_permission(&c)`.

- `goal_check` then failed because `proof_of_p055_fib_safety_wit_4` and the pure entail/return witnesses were missing from `p055_fib_proof_manual.v`.
  Resolution: proved the missing witnesses manually in `p055_fib_proof_manual.v` using `fib_step_int_range`, `fib_seq_step`, `store_int_undef_store_int`, and `problem_55_spec_of_fib_seq`.

- While stabilizing `p055_fib_proof_manual.v`, two script-shape issues appeared:
  - `No such goal` after an over-eager `split_pure_spatial` in `proof_of_p055_fib_entail_wit_1`.
  - Several witness-name / bullet-count mismatches in the pure entailment lemmas.
  Resolution: simplified `proof_of_p055_fib_entail_wit_1` to `pre_process.` and rewrote the remaining proofs against the actual generated goal shapes.

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/LLM_bench/Algorithms/house_robber/house_robber.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`

Final Result: Success
