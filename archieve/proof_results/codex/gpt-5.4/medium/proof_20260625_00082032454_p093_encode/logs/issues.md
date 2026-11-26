## Issue 1: Runner-level Coq compile blocker after successful symexec

- scope: `SeparationLogic/examples/CAV/proof_20260625_00082032454_p093_encode`
- stage: final-check compile sequence, before any manual proof edit
- status: blocked

### What succeeded

- Ran symexec exactly once from `QualifiedCProgramming/` with the prompt-specified command.
- Symexec completed successfully and generated:
  - `p093_encode_goal.v`
  - `p093_encode_proof_auto.v`
  - `p093_encode_proof_manual.v`
  - `p093_encode_goal_check.v`

### Blocking evidence

Using the prompt-specified compile sequence from `SeparationLogic/`:

```text
coqc ... examples/CAV/proof_20260625_00082032454_p093_encode/deps/p093_encode.v
```

fails with:

```text
File "./examples/CAV/proof_20260625_00082032454_p093_encode/deps/p093_encode.v", line 61, characters 15-28:
Error: Cannot find a physical path bound to logical path string_bridge.
```

After compiling `string_bridge.v`, compiling:

```text
coqc ... examples/CAV/proof_20260625_00082032454_p093_encode/p093_encode_goal.v
```

fails with:

```text
File "./examples/CAV/proof_20260625_00082032454_p093_encode/p093_encode_goal.v", line 19, characters 15-26:
Error: Cannot find a physical path bound to logical path p093_encode.
```

When the goal file is compiled with an extra preload not present in the runner command:

```text
coqc ... -ri string_bridge p093_encode_goal.v
```

the goal compiles, which shows the generated pipeline is blocked by the staged import/loadpath boundary, not by a proved semantic mismatch in the function contract or program body.

### Diagnosis

- The staged C imports only `p093_encode`:
  - `/*@ Import Coq Require Import p093_encode */`
- The generated goal uses `ascii_range`.
- `ascii_range` is defined in `deps/string_bridge.v`.
- `deps/p093_encode.v` does `Require Import string_bridge`, but it does not make `ascii_range` available to `p093_encode_goal.v` under the runner compile command as currently staged.
- An earlier workspace variant of this case imported both `string_bridge` and `p093_encode`, but this proof-only run is not allowed to edit the staged C annotation imports or anything under `deps/`.

### Why this stops the proof stage

- `p093_encode_goal.v` does not compile under the runner command sequence.
- Therefore `p093_encode_proof_auto.v`, `p093_encode_proof_manual.v`, and `p093_encode_goal_check.v` cannot be validated by the required final-check flow.
- The blocker is not a confirmed `contract_program_mismatch_blocker`; it is a staged import/loadpath issue outside the allowed proof-only edit boundary.

### Allowed-boundary decision

- Did not edit:
  - staged C executable code
  - function contracts
  - loop invariants / assertions / annotations
  - `deps/`
  - generated `goal/proof_auto/goal_check`
- Left `p093_encode_proof_manual.v` unchanged from the symexec-generated skeleton because the case cannot enter a valid proof/final-check loop under the runner compile path.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260625_00082032454_p093_encode/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260625_00082032454_p093_encode/logs/agent_last_message_20260625_000820.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
