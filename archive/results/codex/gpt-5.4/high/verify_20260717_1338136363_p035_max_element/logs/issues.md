# Issues

- 2026-07-17: initial symbolic execution failed on `QCP_examples/CAV/verify_20260717_1338136363_p035_max_element/verify_20260717_1338136363_p035_max_element.c` with `Lack of assertions in some paths for the loop!`. Fixed by adding a loop invariant and loop-body assertion based on `problem_35_prefix(xs, i, current)`.
- 2026-07-17: `SeparationLogic/examples/CAV/verify_20260717_1338136363_p035_max_element/p035_max_element_proof_manual.v` was pre-existing and empty, so `symexec` refused to regenerate the manual skeleton and `p035_max_element_goal_check.v` could not import the expected manual proof module. Backed up the target `.v` files into `SeparationLogic/examples/CAV/verify_20260717_1338136363_p035_max_element/.tmp/`, removed the empty manual file, reran `symexec`, and filled the generated witness proofs.
- Manual proof work completed in `SeparationLogic/examples/CAV/verify_20260717_1338136363_p035_max_element/p035_max_element_proof_manual.v` for:
  - `proof_of_max_element_entail_wit_1_split_goal_1`
  - `proof_of_max_element_entail_wit_1`
  - `proof_of_max_element_entail_wit_2_1_split_goal_1`
  - `proof_of_max_element_entail_wit_2_1`
  - `proof_of_max_element_entail_wit_2_2_split_goal_1`
  - `proof_of_max_element_entail_wit_2_2`
  - `proof_of_max_element_return_wit_1_split_goal_1`
  - `proof_of_max_element_return_wit_1`
- Official examples/docs actually consulted during repair:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/LLM_bench/Algorithms/house_robber/house_robber.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/stdlib/string_lib.v`
  - `tutorial/T1-2 用断言标注辅助验证.md` via indexed search
  - repo/QCP workflow docs listed in the runner prompt
- Final local checks passed:
  - prescribed `symexec` command
  - `coqc` on `deps/p035_max_element.v`
  - `coqc` on `p035_max_element_goal.v`
  - `coqc` on `p035_max_element_proof_auto.v`
  - `coqc` on `p035_max_element_proof_manual.v`
  - `coqc` on `p035_max_element_goal_check.v`
  - scan for `Admitted.`, `Abort.`, and extra `Axiom` in final manual/spec files
  - scan for forbidden lemmas in final manual proof file

Final Result: Success
