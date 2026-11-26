## contract_program_mismatch_blocker

- Failure gate: `symexec` cannot discharge the read-only `strncmp` callee precondition inside `filter_by_prefix`.
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/p029_filter_by_prefix_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/p029_filter_by_prefix_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/p029_filter_by_prefix_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260709_23172630183_p029_filter_by_prefix -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/verify_20260709_23172630183_p029_filter_by_prefix.c --no-exec-info`
- Latest error:
  `fatal error: Prefill Evaluation failed: Find error in Precondition for function call in (null) branch`
  at `QCP_examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/verify_20260709_23172630183_p029_filter_by_prefix.c:195:8`
- Read-only contract/interface conflict:
  `filter_by_prefix` receives row strings through `CharPtrArray2::full(strings, strings_size, rows)` plus the pure predicate `rows_well_formed_29(rows, strings_size)`.
  The read-only `strncmp` declaration in `QCP_examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/string.h` requires a `store_string(s1, str1)`-style view and the usual `valid_string/ string_length` facts for the extracted row.
  Under the current staged mirror, symexec still rejects the call even after exposing the current row in all of the following annotation shapes:
  `CharPtrArray2::missing_i + data_at + CharArray::full(cur, Zlength(row), row)`,
  `CharPtrArray2::missing_i + data_at + store_string(cur, row_payload_z_29(...))`,
  and the exact expanded `CharArray::full(cur, string_length(payload)+1, c_string(payload))` form expected after `store_string` unfolds.
- Why this cannot be repaired in-scope:
  The needed bridge lives in read-only artifacts for this run: the staged bare dep `SeparationLogic/examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/deps/p029_filter_by_prefix.v` and the case-local read-only library contract in `QCP_examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/string.h`.
  The allowed writable scope for this task does not permit changing those staged contracts/spec deps, and symexec must succeed before there is any usable manual VC/proof path.
- Related artifacts:
  `SeparationLogic/examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/p029_filter_by_prefix_goal.v`
  `SeparationLogic/examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/p029_filter_by_prefix_proof_auto.v`
  `SeparationLogic/examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/p029_filter_by_prefix_proof_manual.v`
  `SeparationLogic/examples/CAV/verify_20260709_23172630183_p029_filter_by_prefix/p029_filter_by_prefix_goal_check.v`
  These files were created only as partial/empty outputs because symexec stops at the call-precondition gate.
- Additional environment constraint:
  The official `qcp-mcp` annotation loop required by the repo workflow is not available as a session tool here, so the only available checker was direct `symexec`; the blocker above is therefore the hard gate reached in this environment.

Final Result: Fail
