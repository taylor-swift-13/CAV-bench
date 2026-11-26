# Issues

## Current blocker

- Gate: annotation / symbolic execution.
- Command: the exact `linux-binary/symexec` command from the runner prompt.
- Current failure:
  `Cannot derive the precondition of function strncmp for spec (null)` at the `cmp = strncmp(cur, prefix, plen);` call.
- Active files:
  - `QCP_examples/CAV/verify_20260630_2025299790_p029_filter_by_prefix/verify_20260630_2025299790_p029_filter_by_prefix.c`
  - `SeparationLogic/examples/CAV/verify_20260630_2025299790_p029_filter_by_prefix/deps/p029_filter_by_prefix.v`

## What was tried

- Read required repo and QCP skills/docs.
- Confirmed `deps/p029_filter_by_prefix.v` compiles with the runner coqc flags.
- Added loop/state annotation to expose:
  - current row opened from `CharPtrArray2::full`
  - current row payload validity
  - `store_string(prefix, prefix_l)`
  - output pointer-array segment/undef segment state
  - `filter_prefix_state_29`
- Spawned `annotation-subagent`; it returned `blocked` with the same `strncmp` precondition failure.
- Tested explicit `where` instantiations for `strncmp`; QCP rejected assertion existentials as undeclared and rejected nested row-payload prefill with a precondition error.
- Tested whether the copied local `string.h` could override the stdlib declaration; the mandated include search still behaved as though the stdlib `strncmp` contract was used.

## Assessment

No contract-program mismatch was confirmed. The C program and staged mathematical spec both express prefix filtering. The remaining blocker is the QCP frontend/call-site annotation shape for instantiating the stdlib `strncmp` `With str1 str2` parameters from a `CharPtrArray2` row inside the loop.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260630_2025299790_p029_filter_by_prefix/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260630_2025299790_p029_filter_by_prefix/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260630_2025299790_p029_filter_by_prefix/logs/agent_last_message_20260630_202529.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
