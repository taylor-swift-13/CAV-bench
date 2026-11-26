## Issues

- `symexec` initially failed at `strncmp(cur, prefix, plen)` because the loop body did not expose `store_string(cur, ...)`, `plen == string_length(prefix_l)`, or the current `CharPtrArray2` row cell. Fixed by adding a predicate-first loop invariant plus loop-body `Assert` blocks around the row read and `strncmp` call in [verify_20260627_1015592658_p029_filter_by_prefix.c](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/verify_20260627_1015592658_p029_filter_by_prefix.c:40).

- A second `symexec` run failed with `Fail to Remove Memory Permission of cur`, caused by the final `Assert` dropping the live local stores for `cur` and `cmp`. Fixed by preserving them in the final `Assert` in [verify_20260627_1015592658_p029_filter_by_prefix.c](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/verify_20260627_1015592658_p029_filter_by_prefix.c:155).

- `symexec` now runs to the end and regenerates:
  - [p029_filter_by_prefix_goal.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/p029_filter_by_prefix_goal.v:1)
  - [p029_filter_by_prefix_proof_auto.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/p029_filter_by_prefix_proof_auto.v:1)
  - [p029_filter_by_prefix_proof_manual.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/p029_filter_by_prefix_proof_manual.v:1)
  - [p029_filter_by_prefix_goal_check.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/p029_filter_by_prefix_goal_check.v:1)

- Final-check is currently blocked before manual proof compilation because the staged read-only dep file fails its own compile step under the runner-prescribed command:

```text
cd SeparationLogic && coqc ... examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/deps/p029_filter_by_prefix.v
File "./examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/deps/p029_filter_by_prefix.v", line 449, characters 0-2:
Error: Syntax error: illegal begin of vernac.
```

- The failing location is in the read-only staged deps file [p029_filter_by_prefix.v](/home/yangfp/CAV/DLC/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260627_1015592658_p029_filter_by_prefix/deps/p029_filter_by_prefix.v:445). Under the prompt rules, `deps/` is read-only, so this blocker cannot be fixed from the writable case files.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260627_1015592658_p029_filter_by_prefix/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260627_1015592658_p029_filter_by_prefix/logs/agent_last_message_20260627_101559.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
