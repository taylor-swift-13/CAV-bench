# Issues

## Encountered

- Initial symexec after the first loop invariant failed at `verify_20260625_21545028669_p046_fib4.c:66`:
  `cannot find the program variable next(338) in assertion`.
  Resolution: initialized `next` to `0` and preserved it in the loop invariant with `next == d`.
- After symexec succeeded, `p046_fib4_proof_manual.v` was empty because symexec preserved the pre-existing file.
  `goal_check.v` failed with missing `proof_of_p046_fib4_safety_wit_15`.
  Resolution: proved the ten missing manual witnesses in `p046_fib4_proof_manual.v`.

## References Read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_proof_manual.v`

## Final Status

- Symexec reached end of `p046_fib4`.
- Final dependency-ordered `coqc` sequence passed through `p046_fib4_goal_check.v`.
- `p046_fib4_proof_manual.v` has no `Admitted` or `Axiom`.
- No case-local `common_case_formal_lib` exists for this case.
- Case `.tmp` scratch and `.aux` files were cleaned.

Final Result: Success
