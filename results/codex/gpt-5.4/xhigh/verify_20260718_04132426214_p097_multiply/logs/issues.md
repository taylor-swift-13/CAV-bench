# Issues

- Initial `coqc` on `p097_multiply_goal.v` failed because bare `Require Import p097_multiply` collided with another CAV workspace that also exposed `p097_multiply.vo`.
- Fixed the import collision by changing the active C annotation import to `SimpleC.EE.CAV.verify_20260718_04132426214_p097_multiply.deps.p097_multiply`, then patching the active manual proof import to the same qualified path and rerunning `symexec`.
- The staged read-only bare spec under `deps/p097_multiply.v` did not produce a usable local `.vo` for downstream imports. To keep the original staged spec unchanged, a case-local mirror was compiled at `SeparationLogic/examples/CAV/verify_20260718_04132426214_p097_multiply/.tmp/deps_compile/p097_multiply.v` under the same logical library name for the final ordered `coqc` sequence.
- `proof_of_multiply_safety_wit_1` needed remainder bounds for C `%`; the successful proof used `Z.rem_bound_pos_pos`, `Z.mul_le_mono_nonneg`, and `Z.mul_nonneg_nonneg`.
- `proof_of_multiply_return_wit_1` needed the bridge from nonnegative C remainder to mathematical modulo; the successful proof used `Z.rem_mod_nonneg`.
- Official references actually read during the fix:
  `SeparationLogic/examples/QCP_demos_LLM/simple_arith/delta_proof_manual.v`
  `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v`
  `SeparationLogic/examples/QCP_demos_LLM/simple_arith/gcd_proof_manual.v`
  `SeparationLogic/examples/QCP_demos_LLM/simple_arith/exgcd_proof_manual.v`
  `SeparationLogic/examples/LLM_bench/Algorithms/multiple_knapsack/multiple_knapsack_proof_manual.v`
  `SeparationLogic/examples/LLM_bench/Algorithms/multiple_knapsack/multiple_knapsack_lib.v`
  `SeparationLogic/examples/LLM_bench/Algorithms/manacher/manacher_lib.v`

Final Result: Success
