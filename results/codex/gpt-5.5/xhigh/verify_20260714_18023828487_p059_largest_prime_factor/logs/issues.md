# Issues

## Resolved

- Initial canonical symexec failed with `Lack of assertions in some paths for the loop` at the inner `while`. Added outer `lpf_inv` and inner `lpf_while_inv` annotations to the active C file.
- A direct quantified remainder/divisibility invariant was tried and rejected by QCP as inconsistent, so the annotation was restored to the accepted `lpf_while_inv` shape.
- `p059_largest_prime_factor_proof_manual.v` was empty after symexec because the file already existed. Filled all generated manual witness lemmas directly in the active Coq mirror.
- Manual proof required local number-theory arguments for quotient preservation, prime divisors, Gauss divisibility, and final largest-prime-factor maximality.

## References Read

- Repo skill: `../skills/verify/SKILL.md`.
- QCP skill/docs under `.agents/skills/`, including annotation, VC checking, group-worker proof, and final-check guides.
- Allowed examples: `QCP_examples/QCP_demos_LLM/simple_arith/test_prime.c`, `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_lib.v`, `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_proof_manual.v`, plus small arithmetic examples `add.c` and `gcd.c`.

## Final Status

- Canonical symexec reached the end of `largest_prime_factor`.
- Dependency-ordered Coq compile passed through `deps/p059_largest_prime_factor.v`, goal, proof_auto, proof_manual, and goal_check.
- No `Admitted.`, `Axiom`, `Abort.`, forbidden lemma usage, or non-witness top-level declarations were found in `proof_manual.v`.
