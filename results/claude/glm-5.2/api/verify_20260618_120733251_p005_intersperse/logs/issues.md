# Issues

- Initial audit failed in `symexec` at `verify_20260618_120733251_p005_intersperse.c:33:8` with `Assign Exec fail` because the loop lacked an invariant exposing initialized `out` prefix and remaining undefined suffix.
- Added a loop `Inv Assert` preserving `numbers` ownership, `out` prefix segment, undefined output suffix, bounds, and `k == 2 * i - 1`.
- Removed unused external Coq import for `p005_intersperse`; it had no staged dependency and caused generated goal compilation to fail.
- Filled manual proofs for the three generated non-auto obligations: initialization entailment, loop-step entailment, and return entailment.

Related official examples/docs consulted: `QCP_examples/QCP_demos_LLM/array_auto.c`, `QCP_examples/QCP_demos_LLM/sum.c`, `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`, QCP annotation/proving/final-check skill docs.
