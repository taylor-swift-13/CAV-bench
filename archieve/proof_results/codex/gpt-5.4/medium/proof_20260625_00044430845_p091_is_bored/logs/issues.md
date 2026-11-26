## Issues

- status: blocked
- stage: final-check precondition / goal compilation
- case: `p091_is_bored`

### Confirmed blocker

The required QCP compile sequence fails before `p091_is_bored_proof_manual.v` is even typechecked.

Reproduced with the runner-equivalent command:

```bash
cd SeparationLogic && coqc -Q examples/CAV/proof_20260625_00044430845_p091_is_bored/deps '' -R SeparationLogic SimpleC.SL -R unifysl Logic -R sets SetsClass -R compcert_lib compcert.lib -R auxlibs AUXLib -R examples SimpleC.EE -R StrategyLib SimpleC.StrategyLib -R Common SimpleC.Common -R fixedpoints FP -R MonadLib MonadLib -R listlib ListLib examples/CAV/proof_20260625_00044430845_p091_is_bored/p091_is_bored_goal.v
```

Observed error:

```text
File "./examples/CAV/proof_20260625_00044430845_p091_is_bored/p091_is_bored_goal.v", line 31, characters 11-22:
Error: The reference ascii_range was not found in the current environment.
```

### Diagnosis

- `deps/string_bridge.v` does define `ascii_range`.
- `deps/p091_is_bored.v` uses `Require Import string_bridge`.
- `p091_is_bored_goal.v` refers to `ascii_range` directly after importing `p091_is_bored`.
- Under the required audit command, `Require Import string_bridge` is not enough to re-export `ascii_range` into the goal file's environment.
- Because the user explicitly forbade edits to `deps/`, `goal.v`, `proof_auto.v`, `goal_check.v`, and the annotated C, there is no allowed in-scope file change that can make the required final-check sequence succeed.

### What was verified

- `symexec` was run exactly once and completed successfully.
- Source integrity audit passed before compilation failed.
- The standard case audit script `SeparationLogic/examples/CAV/proof_20260625_00044430845_p091_is_bored/run_audit.sh` fails at the same `goal.v` compilation step.

### Blocker classification

- This is **not** a confirmed `contract_program_mismatch_blocker`.
- This is a compile/load-path/export blocker in the staged case dependencies.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260625_00044430845_p091_is_bored/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260625_00044430845_p091_is_bored/logs/agent_last_message_20260625_000445.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
