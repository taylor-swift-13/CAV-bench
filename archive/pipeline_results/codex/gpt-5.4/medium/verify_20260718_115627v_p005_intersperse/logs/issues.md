# Issues

- `symexec` initially failed on `verify_20260718_115627v_p005_intersperse.c` because the write loop had no invariant.
- A direct quantified postcondition/invariant shape triggered malformed generated goals (`p005_intersperse_goal.v` had free variables like `i`/`i_2` in generated split goals, so `goal.v` could not compile).
- The fix was to replace the index-quantified output characterization with a case-local pure list function `intersperse_list` imported from `p005_intersperse_lib.v`, then restate the loop/resource assertions using `IntArray::seg/full(..., intersperse_list(...))`.
- Early-return and final branch assertions also needed explicit live-local facts (`k`, then `i`/`k`) so QCP could remove local permissions cleanly.

# References Used

- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
- `QCP_examples/LLM_bench/Algorithms/discretize/discretize.c`
- `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c`

# Result

- `symexec` succeeded with the staged command from the prompt.
- Coq compilation succeeded for:
  - `p005_intersperse_lib.v`
  - `p005_intersperse_goal.v`
  - `p005_intersperse_proof_auto.v`
  - `p005_intersperse_proof_manual.v`
  - `p005_intersperse_goal_check.v`
- `p005_intersperse_proof_manual.v` compiled as generated after the annotation fix; no additional manual proof body was required in this final VC shape.

Final Result: Success
