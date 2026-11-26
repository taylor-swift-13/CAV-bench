## Issues

- 2026-06-16: `linux-binary/symexec` initially failed in `signed_digit_score` because the three `while` loops had no `Inv Assert`. I added predicate-first loop annotations for:
  - first-digit scan
  - highest-power-of-10 scan
  - tail-digit accumulation
  - copy loop in `p145_order_by_points`
  - outer and inner bubble-sort loops in `p145_order_by_points`

- 2026-06-16: after the first annotation pass, symexec hit local-resource / full-assertion issues:
  - `Fail to Remove Memory Permission of msd` at `signed_digit_score` return
  - missing loop-entry variables `out`, `i`, and `j`
  These were fixed by adding explicit bridge facts so the relevant live locals stayed present in the full assertions.

- 2026-06-16: symexec now reaches the end of `p145_order_by_points` and refreshes:
  - `SeparationLogic/examples/CAV/verify_20260616_2308437625_p145_order_by_points/p145_order_by_points_goal.v`
  - `SeparationLogic/examples/CAV/verify_20260616_2308437625_p145_order_by_points/p145_order_by_points_proof_auto.v`
  - `SeparationLogic/examples/CAV/verify_20260616_2308437625_p145_order_by_points/p145_order_by_points_goal_check.v`

- 2026-06-16: final progress is blocked by missing read-only staged deps, not by the contract/program semantics.
  Evidence:
  - the runner-required path `SeparationLogic/examples/CAV/verify_20260616_2308437625_p145_order_by_points/deps/` does not exist in the active QCP mirror
  - the runner-required file `SeparationLogic/examples/CAV/verify_20260616_2308437625_p145_order_by_points/deps/p145_order_by_points.v` does not exist
  - the first required `coqc` command fails immediately with:
    - `Cannot open examples/CAV/verify_20260616_2308437625_p145_order_by_points/deps`
    - `Can't find file ./examples/CAV/verify_20260616_2308437625_p145_order_by_points/deps/p145_order_by_points.v`

- Impact:
  - `p145_order_by_points_goal.v` imports `Require Import p145_order_by_points`
  - `p145_order_by_points_proof_auto.v` also imports `Require Import p145_order_by_points`
  - without the staged bare spec dependency, neither dependency-ordered `coqc` nor any manual proof completion can be validated in the allowed workspace

- Reference cases consulted:
  - `QCP_examples/QCP_demos_LLM/sortArray.c`
  - `QCP_examples/QCP_demos_LLM/sortArray2.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sortArray_lib.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`
  - `QCP_examples/QCP_demos_LLM/array_cases.c`
  - `QCP_examples/QCP_demos_LLM/array_auto.c`

- Next required external fix:
  - restore the read-only staged deps directory and the file `deps/p145_order_by_points.v` in the active QCP mirror
  - then rerun the required compile chain and continue with VC proof / audit

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_2308437625_p145_order_by_points/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_2308437625_p145_order_by_points/logs/agent_last_message_20260616_230843.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
