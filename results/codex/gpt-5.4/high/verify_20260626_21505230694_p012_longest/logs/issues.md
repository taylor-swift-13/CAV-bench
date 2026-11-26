## Issues

- Symexec initially failed because the active header mirror was missing `string.strategies`, while [string.h](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260626_21505230694_p012_longest/string.h:22) includes it. Resolved by adding a local copy at [string.strategies](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260626_21505230694_p012_longest/string.strategies:1) from the allowed stdlib strategy source.

- Symexec then failed on the live local `cur` at [verify_20260626_21505230694_p012_longest.c](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260626_21505230694_p012_longest/verify_20260626_21505230694_p012_longest.c:79). Resolved by making the loop annotations keep the live locals explicit and by exposing the selected row as `store_string(cur, row_payload_z_12(...))` for the `strlen` call.

- Symexec now succeeds to file end with the active annotated C at [verify_20260626_21505230694_p012_longest.c](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260626_21505230694_p012_longest/verify_20260626_21505230694_p012_longest.c:1) and generated:
  - [p012_longest_goal.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260626_21505230694_p012_longest/p012_longest_goal.v:1)
  - [p012_longest_proof_auto.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260626_21505230694_p012_longest/p012_longest_proof_auto.v:1)
  - [p012_longest_goal_check.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260626_21505230694_p012_longest/p012_longest_goal_check.v:1)

- Official compile is blocked by the staged read-only dep file itself. Using the repo's compile command shape with the minimal load-path workaround needed in this shell (`COQPATH=.`), compiling [deps/p012_longest.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260626_21505230694_p012_longest/deps/p012_longest.v:220) fails inside its own proof script:

```text
File "./examples/CAV/verify_20260626_21505230694_p012_longest/deps/p012_longest.v", line 220, characters 4-35:
Error: Found no subterm matching "Z.of_nat (length (row_string_z_12 ?M2691))"
in the current goal.
```

- This blocker is outside the allowed write set because `SeparationLogic/examples/CAV/verify_20260626_21505230694_p012_longest/deps/` is runner-staged read-only input. Until that dep proof is repaired upstream or the write boundary is relaxed, the dependency-ordered `coqc` sequence cannot complete, so `proof_manual`/`goal_check` final acceptance cannot be finished in this mirror.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_21505230694_p012_longest/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_21505230694_p012_longest/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260626_21505230694_p012_longest/logs/agent_last_message_20260626_215053.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
