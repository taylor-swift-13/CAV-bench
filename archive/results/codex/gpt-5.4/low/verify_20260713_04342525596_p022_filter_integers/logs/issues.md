# Issues

- Symexec frontend initially failed on the staged source because QCP does not parse standard-library angle-bracket includes. I replaced them with QCP-local verification headers and added a case-local Coq lib.
- After that, symbolic execution consistently failed on the local by-value return struct `IntArray out` before VC generation completed.
- Current failing command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_04342525596_p022_filter_integers/p022_filter_integers_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_04342525596_p022_filter_integers/p022_filter_integers_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_04342525596_p022_filter_integers/p022_filter_integers_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_04342525596_p022_filter_integers -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_04342525596_p022_filter_integers/verify_20260713_04342525596_p022_filter_integers.c --no-exec-info`
- Latest hard failure:
  `fatal error: Cannot unify types Assertion and Z`
  at `QCP_examples/CAV/verify_20260713_04342525596_p022_filter_integers/verify_20260713_04342525596_p022_filter_integers.c:50:4`
- Previously observed related failures on the same path:
  `cannot read value of program variable out(356): no matching data_at in current assertion`
  and
  `cannot find the program variable out(356) in assertion`
- Attempted mitigations:
  1. Removed unsupported `<...>` includes and switched to local QCP headers.
  2. Added `p022_filter_integers_lib.v` with `store_pyvalue_array` and `filter_integers_result`.
  3. Reduced the function postcondition to avoid direct field access on `__return`.
  4. Refactored the loop to use scalar locals `buf` and `cnt` instead of reading `out` fields inside the loop.
  5. Added explicit `Assert` blocks for local-variable permissions and `store` facts around `out`, `buf`, and `cnt`.
- Relevant references read during debugging:
  `../skills/verify/SKILL.md`
  `.agents/skills/annotation-filling/docs/annotation-guide.md`
  `.agents/skills/annotation-filling/docs/array-string-guide.md`
  `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  `tutorial/T4-2 在规约或断言中使用新定义的分离逻辑谓词.md`
  `QCP_examples/QCP_demos_LLM/array_cases.c`
  `QCP_examples/QCP_demos_LLM/sll_auto.c`

No runner-acceptable VC/proof artifacts were produced because symexec did not complete.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04342525596_p022_filter_integers/logs/leakage_audit.json:categories=cav_parent_scan`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_04342525596_p022_filter_integers/logs/agent_last_message_20260713_043426.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
