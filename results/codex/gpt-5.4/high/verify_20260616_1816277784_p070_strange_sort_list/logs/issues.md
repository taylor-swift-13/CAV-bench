# Issues

- Symexec initially failed on both `for` loops with `Lack of assertions in some paths for the loop`.
  - Fixed by adding predicate-first `Inv Assert` blocks:
    - copy loop: copied prefix in `sorted` plus undef suffix
    - output loop: `strange_output_prefix(i, lst_size, sorted_l)` plus undef suffix
- Symexec then failed on the `sort_int_array` call precondition.
  - Fixed by adding bridge `Assert` blocks after the copy loop, after `sort_int_array`, and after the output loop.
- Symexec then failed on memory reads in the output loop branches.
  - Fixed by strengthening the loop invariant with explicit index-range facts and adding branch-local `Assert` bridges.
- After the final annotation round, `linux-binary/symexec ...` succeeds and regenerates:
  - `p070_strange_sort_list_goal.v`
  - `p070_strange_sort_list_proof_auto.v`
  - `p070_strange_sort_list_proof_manual.v`
  - `p070_strange_sort_list_goal_check.v`
- Manual proof skeleton now contains these obligations:
  - `proof_of_p070_strange_sort_list_entail_wit_1`
  - `proof_of_p070_strange_sort_list_entail_wit_2`
  - `proof_of_p070_strange_sort_list_entail_wit_3`
  - `proof_of_p070_strange_sort_list_entail_wit_5`
  - `proof_of_p070_strange_sort_list_entail_wit_6`
  - `proof_of_p070_strange_sort_list_entail_wit_7`
  - `proof_of_p070_strange_sort_list_entail_wit_8_1`
  - `proof_of_p070_strange_sort_list_entail_wit_8_2`
  - `proof_of_p070_strange_sort_list_entail_wit_9`
  - `proof_of_p070_strange_sort_list_return_wit_1`
- Current blocker is not a contract/program mismatch.
  - The case-specific bare spec file `deps/p070_strange_sort_list.v` was not staged by the runner.
  - A temporary symlink-backed workaround under case `.tmp/deps/` lets `goal.v` compile, but the exact repo-provided compile sequence still fails when `proof_auto.v` tries to import `SimpleC.EE.CAV.verify_20260616_1816277784_p070_strange_sort_list.p070_strange_sort_list_goal`.
  - Observed failure:
    - `Cannot find a physical path bound to logical path p070_strange_sort_list_goal with prefix SimpleC.EE.CAV.verify_20260616_1816277784_p070_strange_sort_list.`
  - Because the required audit script re-runs the exact compile chain, this environment/load-path issue prevents a valid `run_audit.sh` success even though symexec and the manual-proof editing work progressed.

# References Read

- Repo skill:
  - `../skills/verify/SKILL.md`
- QCP skills:
  - `.agents/skills/verification-orchestrator/SKILL.md`
  - `.agents/skills/annotation-filling/SKILL.md`
  - `.agents/skills/annotation-checking/SKILL.md`
  - `.agents/skills/vc-checking/SKILL.md`
  - `.agents/skills/vc-proving/SKILL.md`
  - `.agents/skills/final-check/SKILL.md`
- Key docs:
  - `.agents/skills/verification-orchestrator/docs/state-machine.md`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/final-check/docs/coq-compilation.md`
- Style examples consulted:
  - `QCP_examples/QCP_demos_LLM/sortArray.c`
  - `QCP_examples/QCP_demos_LLM/array_cases.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sll_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_1816277784_p070_strange_sort_list/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_1816277784_p070_strange_sort_list/logs/agent_last_message_20260616_181627.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
