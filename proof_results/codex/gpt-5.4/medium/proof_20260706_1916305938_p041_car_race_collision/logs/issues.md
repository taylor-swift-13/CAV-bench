# Issues

## contract_program_mismatch_blocker

- Gate: final-check compile, before manual proof checking.
- Symexec status: passed once from `QualifiedCProgramming`; generated files were refreshed and symbolic execution reached the end of `car_race_collision`.
- Failing command: `cd SeparationLogic && coqc -Q examples/CAV/proof_20260706_1916305938_p041_car_race_collision/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R stdlib SimpleC.StdLib -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260706_1916305938_p041_car_race_collision/p041_car_race_collision_goal.v`
- Error:

```text
File "./examples/CAV/proof_20260706_1916305938_p041_car_race_collision/p041_car_race_collision_goal.v", line 19, characters 15-23:
Error: Cannot find a physical path bound to logical path coins_41.
```

- Cause: the staged annotated C imports `coins_41` and declares `problem_41_spec_z`, so symexec generated `Require Import coins_41` in the case `goal/proof_auto/proof_manual` files. The active deps directory contains only `deps/p041_car_race_collision.v`, which defines `problem_41_spec` on `nat` and does not provide a `coins_41` module or `problem_41_spec_z`.
- Why proof-stage work cannot repair it: `p041_car_race_collision_goal.v` fails before `p041_car_race_collision_proof_manual.v` is typechecked. Repair would require changing the staged contract/imports or adding/renaming a dependency module, both outside the permitted proof-stage write set.
- Manual proof status: not edited, because the generated goal file cannot compile under the provided final-check load path.

Final Result: Fail

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_1916305938_p041_car_race_collision/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_1916305938_p041_car_race_collision/logs/agent_last_message_20260706_191630.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
