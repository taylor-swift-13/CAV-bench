# Issues

Case: `verify_20260701_03172421786_p150_x_or_y`

## Resolved

- Annotation was initially missing the divisor-search loop invariant needed to connect `isp` with primality. Added a predicate-first invariant tracking absence/existence of divisors in `[2, i)` and a post-loop assertion connecting the invariant to `problem_150_spec`.
- `qcp-mcp` was unavailable to the annotation subagent; it used scratch-only `linux-binary/symexec` feedback. Scratch symexec first reported a local `i` reclaim issue at the post-loop assertion; retaining `2 <= i && i <= n` in the assertion fixed it.
- `proof_auto.v` was once compiled before the generated goal `.vo` was available, producing a load-path error. Rerunning in dependency order fixed it.
- One `goal_check.v` compile attempt used a mistyped `compcert` load path. Rerunning the exact runner command succeeded.
- Manual proof obligation `p150_x_or_y_entail_wit_2` needed a primality bridge from the loop invariant and exit guard. The final proof uses local proof steps with `Znumtheory.not_prime_divide`, `Znumtheory.prime_divisors`, and `Z.rem_divide`; no helper lemma or formal lib change was added.

## Final State

- Formal symexec reached the end of `p150_x_or_y`.
- `deps/p150_x_or_y.v`, `p150_x_or_y_goal.v`, `p150_x_or_y_proof_auto.v`, `p150_x_or_y_proof_manual.v`, and `p150_x_or_y_goal_check.v` compiled in dependency order.
- `p150_x_or_y_proof_manual.v` has no `Admitted.` or `Axiom`, and contains only the six expected witness lemmas.
- Case-local `.tmp` and Coq side products were removed. `logs/.tmp` contains sandbox-managed mount entries that were busy during cleanup and are not workflow scratch.

## References Used

- `../skills/verify/SKILL.md`
- QCP official skills and docs requested in the runner prompt.
- Style references: `QCP_examples/QCP_demos_LLM/simple_arith/gcd.c`, `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_goal.v`, `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_proof_manual.v`, `QCP_examples/QCP_demos_LLM/simple_arith/div_test.c`.
