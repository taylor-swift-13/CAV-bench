# Issues

- Initial symexec failed with `Lack of assertions in some paths for the loop` at the `while` loop. Fixed by adding a loop `Inv Assert` tracking input bridges, bounds, and the external mathematical invariant `sp_inv(x@pre, n@pre, count, p)`.
- Audit then failed at `goal_check.v` because several generated witnesses were not supplied by `proof_auto.v`. Added manual proofs in `p076_is_simple_power_proof_manual.v` for the missing safety, entailment, and return witnesses.
- Proof-specific issue: return-on-timeout (`count >= 100`) needed a mathematical argument that no power can match when `n = 1` (contradicts the invariant) or `n >= 2` (any exponent at least 100 exceeds `INT_MAX`). Solved using `Z.pow_le_mono_l`, `Z.pow_le_mono_r`, and a computed bound `2147483647 < 2 ^ 100`.

## References read

- Repo CAV verify skill: `../skills/verify/SKILL.md`.
- QCP workflow skills and required docs under `.agents/skills/`.
- Related official examples: `QCP_examples/QCP_demos_LLM/sum.c`, `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`.

## Final audit

- Command: `bash SeparationLogic/examples/CAV/verify_20260617_1256531247_p076_is_simple_power/run_audit.sh`
- Result: SUCCESS (exit 0).
