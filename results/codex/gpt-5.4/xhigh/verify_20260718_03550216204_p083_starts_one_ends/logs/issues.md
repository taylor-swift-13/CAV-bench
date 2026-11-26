# Issues

- Symexec initially failed on `QCP_examples/CAV/verify_20260718_03550216204_p083_starts_one_ends/verify_20260718_03550216204_p083_starts_one_ends.c:22` with:
  `Error: Lack of assertions in some paths for the loop!`
  Fix: added a loop invariant preserving `n == n@pre`, `2 <= i <= n@pre`, `out == 18 * Zpow(10, i - 2)`, and the integer bound `0 <= out <= 180000000`.

- Manual loop-step proof required two nontrivial facts in `p083_starts_one_ends_proof_manual.v`:
  `out * 10 = 18 * 10 ^ (i - 1)` and `out * 10 <= 180000000`.
  Fix: used `Z.pow_add_r`, `Z.pow_le_mono_r`, and `Z.mul_le_mono_nonneg_l`.

- Return proof to the staged bare spec could not be discharged by brute-force computation because large unary `nat` terms caused stack overflow.
  Fix: replaced case-by-case `vm_compute` with the symbolic bridge
  `Z2Nat.inj_mul`, `Z2Nat.inj_pow`, and `Z2Nat.inj_sub` to prove
  `problem_83_spec_z n_pre out`.

- Final structure checks:
  `proof_manual.v` contains only witness lemmas.
  No forbidden lemmas were used.
  No `Admitted.` or `Axiom` remain in `proof_manual.v`.

- Official references read during repair:
  `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
  `QCP_examples/QCP_demos_LLM/sum.c`
  `tutorial/T1-2 用断言标注辅助验证.md`
  `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
  `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`
  `SeparationLogic/examples/LLM_bench/Algorithms/rmq/rmq_lib.v`

Final Result: Success
