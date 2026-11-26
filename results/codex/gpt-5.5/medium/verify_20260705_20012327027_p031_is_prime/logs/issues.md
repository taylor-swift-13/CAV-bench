# Issues

- Annotation gate tooling: `qcp-mcp` was not exposed as a usable stateful session in this environment. The annotation-subagent used scratch `symexec` fallback, which reached the end of `is_prime`; main-owned formal `symexec` also succeeded.
- Spec import mismatch: generated files originally imported bare `coins_31`, while the staged read-only dependency is `deps/p031_is_prime.v`. Fixed by changing the C annotation import to the case-local `p031_is_prime_lib` and adding a mathematical Z-level bridge `problem_31_spec_z` over the original nat/bool spec.
- Manual VCs: proved the loop arithmetic witness and return-spec witnesses using the case bridge lemmas. No annotation bug or contract/program mismatch was found.

References read: `QCP_examples/QCP_demos_LLM/simple_arith/*`, `SeparationLogic/examples/QCP_demos_LLM/simple_arith/*`, and the required QCP skill docs listed in the prompt.
