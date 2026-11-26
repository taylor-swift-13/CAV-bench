# Issues

- Date: 2026-07-17
- Case: `p053_add`
- Observed issue: after the first prescribed `symexec` run, [p053_add_proof_manual.v](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260718_0139002780_p053_add/p053_add_proof_manual.v) contained one unfinished manual proof obligation: `proof_of_add_return_wit_1_split_goal_1` ended with `Abort.` and `proof_of_add_return_wit_1` ended with `Admitted.`.
- Root cause: the generated manual proof skeleton for the return VC was not yet discharged; the underlying contract and program semantics were already aligned because `problem_53_spec x y output` is `output = x + y` and the function returns `x + y`.
- Resolution:
  - Proved `proof_of_add_return_wit_1_split_goal_1` with `pre_process.`
  - Proved `proof_of_add_return_wit_1` with `left. pre_process.`
  - No annotation, C implementation, or contract changes were needed.
- Reference materials actually read before editing:
  - [tutorial/T4-1 在规约或断言中使用数学函数和谓词.md](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/tutorial/T4-1%20%E5%9C%A8%E8%A7%84%E7%BA%A6%E6%88%96%E6%96%AD%E8%A8%80%E4%B8%AD%E4%BD%BF%E7%94%A8%E6%95%B0%E5%AD%A6%E5%87%BD%E6%95%B0%E5%92%8C%E8%B0%93%E8%AF%8D.md)
  - [delta_proof_manual.v](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/QCP_demos_LLM/simple_arith/delta_proof_manual.v)
  - [abs_proof_manual.v](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v)
- Validation completed in the active QCP mirror only:
  - prescribed `symexec` command succeeded
  - `coqc` on `deps/p053_add.v` succeeded
  - `coqc` on `p053_add_goal.v` succeeded
  - `coqc` on `p053_add_proof_auto.v` succeeded
  - `coqc` on `p053_add_proof_manual.v` succeeded
  - `coqc` on `p053_add_goal_check.v` succeeded

Final Result: Success
