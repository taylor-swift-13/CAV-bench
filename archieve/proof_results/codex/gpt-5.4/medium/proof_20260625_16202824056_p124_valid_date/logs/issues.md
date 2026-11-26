## Issues

- status: contract_program_mismatch_blocker
- stage: final-check / compile gate before manual proof
- scope: `SeparationLogic/examples/CAV/proof_20260625_16202824056_p124_valid_date`

### What happened

`symexec` completed successfully on `QCP_examples/CAV/proof_20260625_16202824056_p124_valid_date/proof_20260625_16202824056_p124_valid_date.c` and generated:

- `p124_valid_date_goal.v`
- `p124_valid_date_proof_auto.v`
- `p124_valid_date_proof_manual.v`
- `p124_valid_date_goal_check.v`

The first formal compile gate then failed before any manual witness proof could be justified:

```text
File "./examples/CAV/proof_20260625_16202824056_p124_valid_date/p124_valid_date_goal.v", line 34, characters 11-22:
Error: The reference ascii_range was not found in the current environment.
```

### Root cause

The staged annotated C contract uses `ascii_range(l)`:

- `QCP_examples/CAV/proof_20260625_16202824056_p124_valid_date/proof_20260625_16202824056_p124_valid_date.c`

The generated `p124_valid_date_goal.v` also uses `ascii_range` throughout.

The only staged definition found for `ascii_range` is in:

- `SeparationLogic/examples/CAV/proof_20260625_16202824056_p124_valid_date/deps/string_bridge.v`

But `p124_valid_date_goal.v` does not import `string_bridge`, and the staged spec file:

- `SeparationLogic/examples/CAV/proof_20260625_16202824056_p124_valid_date/deps/p124_valid_date.v`

does not re-export `ascii_range` in a way that makes the generated goal typecheck under the runner compile order. As a result, the generated goal is ill-formed before `proof_manual.v` is relevant.

### Why this is a blocker in run-proof mode

- User instruction forbids editing the annotated C, generated goal/proof_auto/goal_check files, or staged deps.
- `proof_manual.v` cannot be proved or even typechecked until `p124_valid_date_goal.v` compiles.
- This is therefore an upstream contract/spec integration mismatch, not a manual-proof gap.

### Commands run

1. `linux-binary/symexec --goal-file=.../p124_valid_date_goal.v --proof-auto-file=.../p124_valid_date_proof_auto.v --proof-manual-file=.../p124_valid_date_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.proof_20260625_16202824056_p124_valid_date -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/proof_20260625_16202824056_p124_valid_date/proof_20260625_16202824056_p124_valid_date.c --no-exec-info`
2. `coqc ... deps/string_bridge.v` succeeded
3. `coqc ... deps/p124_valid_date.v` succeeded
4. `coqc ... p124_valid_date_goal.v` failed with missing `ascii_range`

### Required upstream fix

The staged formal dependency set must expose `ascii_range` to `p124_valid_date_goal.v` without editing generated files during proof-only execution. Until that contract/spec packaging issue is fixed upstream, this case cannot reach the manual proof or final-check success gate under the allowed write boundaries.

Final Result: Fail

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260625_16202824056_p124_valid_date/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260625_16202824056_p124_valid_date/logs/agent_last_message_20260625_162028.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
