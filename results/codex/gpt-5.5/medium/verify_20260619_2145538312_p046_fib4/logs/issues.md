# Issues

## Resolved

- Symexec initially failed at the `for (i = 4; i <= n; i++)` loop with `Lack of assertions in some paths for the loop!`.
  - Fix: added a loop `Inv Assert` tying rolling variables to `fib4(i-4)`, `fib4(i-3)`, `fib4(i-2)`, `fib4(i-1)`, preserving `fib4_step_int_range(n)`-derived integer range facts and `has_permission(&next)`.
  - Annotation check: passed. No new spec/lib definition was introduced; the annotation uses the staged `deps/p046_fib4.v` mathematical sequence contract.

- Formal `p046_fib4_proof_manual.v` was regenerated with seven manual witness obligations.
  - Fix: discharged all witnesses with real Rocq proofs. The main loop-step witness proves a local fuel-stability fact for `fib4_fuel` and uses the recurrence/range hypotheses to preserve the invariant.
  - Helper lib changes: none.

## References Read

- Repo skill: `../skills/verify/SKILL.md`
- QCP skills/docs: requested `.agents/skills/*` files and listed annotation/proof/final-check docs.
- Style examples searched: `QCP_examples/QCP_demos_LLM`, `SeparationLogic/examples/QCP_demos_LLM`, `tutorial`.

## Final Checks

- Symexec reached end of `p046_fib4`.
- Dependency-ordered `coqc` passed for deps, goal, proof_auto, proof_manual, and goal_check.
- `p046_fib4_proof_manual.v` contains no `Admitted`, no `Axiom`, and no helper/top-level definitions beyond witness lemmas.
