# issues

- Symexec initially failed at the loop invariant because live local `next` was missing from the full assertion. Fixed by switching from an existential value binding to `has_permission(&next)`, following the official rolling-state style from `QCP_examples/CAV/verify_20260617_14291924122_p055_fib/verify_20260617_14291924122_p055_fib.c`.
- The first loop invariant version also dropped the execution-range fact `n < 100`, which made the `i + 1` int-range VC underpowered. Fixed by carrying `0 <= n && n < 100` through the invariant.
- Manual proof work was required for loop-step and return witnesses. The key proof pattern reused the same official rolling-Fibonacci case `SeparationLogic/examples/CAV/verify_20260617_14291924122_p055_fib/p055_fib_proof_manual.v`.
- A compile mismatch occurred during intermediate proof development because `proof_manual.v` was being checked against stale compiled `goal.vo`. Fixed by recompiling in the official dependency order: deps, goal, proof_auto, proof_manual, goal_check.
- Final audit result: success.
