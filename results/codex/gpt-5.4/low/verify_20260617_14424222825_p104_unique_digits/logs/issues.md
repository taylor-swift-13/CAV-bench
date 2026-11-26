## Current Issue

- phase: annotation / symexec
- status: blocked on loop annotation, not a confirmed `contract_program_mismatch_blocker`
- failing command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260617_14424222825_p104_unique_digits/p104_unique_digits_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260617_14424222825_p104_unique_digits/p104_unique_digits_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260617_14424222825_p104_unique_digits/p104_unique_digits_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260617_14424222825_p104_unique_digits -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260617_14424222825_p104_unique_digits/verify_20260617_14424222825_p104_unique_digits.c --no-exec-info`

## Symptoms

- initial failure:
  `Error: Lack of assertions in some paths for the loop!` at `has_only_odd_digits_int`
- fixed helper loop with `odd_digit_scan_state` invariant
- current failure:
  `Cannot derive the precondition of Memory Read.` at `QCP_examples/CAV/verify_20260617_14424222825_p104_unique_digits/verify_20260617_14424222825_p104_unique_digits.c:150`
- failing statement:
  `int current = x[i];`

## What Was Tried

- added helper-loop invariant using:
  `odd_digit_scan_state(value, num, u)`
- added main-loop invariant tracking:
  `unique_digits_prefix(input_l, i, output_l)`
- corrected output buffer shape from mistaken `IntArray::full` to:
  `IntArray::seg(data, 0, output_size, output_l) * IntArray::undef_seg(data, output_size, x_size)`
- added explicit bridges and bounds:
  `x == x@pre`, `x_size == x_size@pre`, `x_size == Zlength(input_l)`, `0 <= i <= x_size`
- added explicit null-side conditions for `x` and `data`

## Likely Next Debug Target

- the main-loop invariant is still insufficient for QCP to open `x[i]` at loop entry
- likely need a more QCP-native input-array shape/invariant pattern for indexed reads inside a `for` loop with a declared local `current`
- useful references already checked:
  `QCP_examples/QCP_demos_LLM/sum.c`
  `QCP_examples/QCP_demos_LLM/array_auto.c`
  `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  `tutorial/T3-assertion-and-invariant.md`
  `.agents/skills/annotation-filling/docs/annotation-rules.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260617_14424222825_p104_unique_digits/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260617_14424222825_p104_unique_digits/logs/agent_last_message_20260617_144242.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
