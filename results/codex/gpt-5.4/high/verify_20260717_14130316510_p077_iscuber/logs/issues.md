## Issues

1. `symexec` initially failed on `QCP_examples/CAV/verify_20260717_14130316510_p077_iscuber/verify_20260717_14130316510_p077_iscuber.c` with:
   `Error: Lack of assertions in some paths for the loop!`
   Fix: added a loop invariant for `iscuber` capturing bounds on `i`, the `Zabs(a@pre)` range, and the fact that all prior nonnegative candidates `x < i` are not cubes of `Zabs(a@pre)`. Added a post-loop assertion matching the exit condition used by the final `return 0`.

2. `p077_iscuber_proof_manual.v` started as an empty preexisting file, so `symexec` would not regenerate the manual skeleton.
   Fix: preserved the current generated artifacts under `SeparationLogic/examples/CAV/verify_20260717_14130316510_p077_iscuber/.tmp/`, moved the empty manual file aside, reran `symexec`, and filled the generated manual obligations.

3. Manual proof work required explicit arithmetic reasoning for:
   - `Zabs` orientation in `abs`
   - loop-preservation for the quantified invariant in `iscuber`
   - contradiction proof for `return 0` by deriving `Zabs x < i`
   - witness construction for `return 1` using `i` or `-i` depending on the sign of `a_pre`

## References Read

- `QCP_examples/QCP_demos_LLM/simple_arith/test_prime.c`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_goal.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_proof_manual.v`
- Required repo/QCP skill docs from `../skills/verify/` and `QualifiedCProgramming/.agents/skills/`

## Outcome

- Final staged annotation/proof files compile successfully through `p077_iscuber_goal_check.v`.
- No `Admitted.` / `Axiom` remained in `p077_iscuber_proof_manual.v`.

Final Result: Success
