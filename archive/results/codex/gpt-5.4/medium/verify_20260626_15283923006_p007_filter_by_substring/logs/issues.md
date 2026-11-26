Issue: symexec is blocked at the substring-helper call site in `verify_20260626_15283923006_p007_filter_by_substring.c`.

- First failure was a missing local strategies file for `string.h`; fixed by adding case-local `string.strategies`.
- After that, direct `strstr(cur, substring)` consistently failed at symexec with:
  `Cannot derive the precondition of function strstr for spec (null)`.
- I then tested whether this was caused by the contract content itself:
  - weakened the local `strstr` declaration repeatedly, down to trivial variants;
  - replaced the `strstr` call with a case-local helper declaration `contains_substring_bool`;
  - weakened that helper contract down to `Require emp / Ensure __return == 0 && emp`.
- The failure stayed the same shape:
  `Cannot derive the precondition of function contains_substring_bool for spec (null)`.

Conclusion so far:

- This is not a confirmed `contract_program_mismatch_blocker`.
- The current blocker is a QCP/symexec call-site issue around this substring helper pattern inside the active case.
- No `goal/proof_auto/proof_manual/goal_check` files were generated yet, so proof work could not start.

Relevant paths read during debugging:

- `QCP_examples/CAV/verify_20260626_15283923006_p007_filter_by_substring/verify_20260626_15283923006_p007_filter_by_substring.c`
- `QCP_examples/CAV/verify_20260626_15283923006_p007_filter_by_substring/string.h`
- `QCP_examples/stdlib/string.strategies`
- `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c`
- `QCP_examples/QCP_demos_LLM/ptr_array2_def.h`
- `QCP_examples/LLM_bench/Engineering/string/search.c`
- `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`

Last observed failing command:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260626_15283923006_p007_filter_by_substring/p007_filter_by_substring_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260626_15283923006_p007_filter_by_substring/p007_filter_by_substring_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260626_15283923006_p007_filter_by_substring/p007_filter_by_substring_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260626_15283923006_p007_filter_by_substring -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260626_15283923006_p007_filter_by_substring/verify_20260626_15283923006_p007_filter_by_substring.c --no-exec-info
```

Key error text:

```text
Cannot derive the precondition of function contains_substring_bool for spec (null)
```

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_15283923006_p007_filter_by_substring/logs/verify_audit.json:categories=contract_weakening,executable_c_changed`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260626_15283923006_p007_filter_by_substring/logs/agent_last_message_20260626_152839.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
