## Issues

1. `goal.v` 初次 `coqc` 失败，`Require Import coins_24` 无法从 runner 给定 load-path 解析。
   - 现象：`Cannot find a physical path bound to logical path coins_24`.
   - 修复：在 active Coq 目录新增 [coins_24.v](/home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260706_0320463372_p024_largest_divisor/coins_24.v)，把 active C 的 Coq import 改成 `SimpleC.EE.CAV.verify_20260706_0320463372_p024_largest_divisor.coins_24`，重跑 `symexec`，再先编译 `coins_24.v` 后编译 `goal/proof_auto/proof_manual/goal_check`。

2. `entail_wit_2` 的上界子目标不是纯 `lia`，需要排除边界点 `i = 46340`。
   - 现象：`i + 1 <= 46340` 直接 `nia` 失败。
   - 修复：利用 `i = 46340` 时由 `i * i <= n_pre <= 2147395600 = 46340^2` 推出 `n_pre = 2147395600`，再与 `PreH1 : n_pre % i <> 0` 矛盾，得到 `i < 46340`，从而完成该子目标。

## References Read

- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/two_d_int_array_proof_manual.v`
- `.agents/skills/verification-orchestrator/*`
- `.agents/skills/annotation-filling/*`
- `.agents/skills/annotation-checking/*`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/*`
- `.agents/skills/final-check/*`

Final Result: Success
