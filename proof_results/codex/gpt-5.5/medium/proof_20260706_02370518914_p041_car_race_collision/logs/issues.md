# Issues

## contract_program_mismatch_blocker

- Gate: final-check compile, dependency stage before manual proof.
- Symexec status: passed once from `QualifiedCProgramming`; generated files were refreshed and symbolic execution reached the end of `car_race_collision`.
- Failing command: `cd SeparationLogic && coqc ... examples/CAV/proof_20260706_02370518914_p041_car_race_collision/p041_car_race_collision_goal.v`
- Error:

```text
File "./examples/CAV/proof_20260706_02370518914_p041_car_race_collision/p041_car_race_collision_goal.v", line 19, characters 15-23:
Error: Cannot find a physical path bound to logical path coins_41.
```

- Cause: the staged annotated C imports `coins_41` and declares `problem_41_spec_z`, so symexec generated `Require Import coins_41` in `p041_car_race_collision_goal.v`. The active deps directory contains only `deps/p041_car_race_collision.v`, which defines `problem_41_spec : nat -> nat -> Prop`; it does not provide `coins_41` or `problem_41_spec_z`.
- Why proof cannot repair this: `goal.v` fails before `p041_car_race_collision_proof_manual.v` is checked. Fixing it would require changing the staged C import/contract or adding/renaming a dependency under `deps/`, both explicitly outside the permitted proof-stage write set.
- Manual proof status: not edited, because the current generated goal file cannot compile.

Final Result: Fail

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_02370518914_p041_car_race_collision/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_02370518914_p041_car_race_collision/logs/agent_last_message_20260706_023706.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
