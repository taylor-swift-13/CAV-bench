# Issues

## tooling_input_parser_blocker

- Case: `p045_triangle_area`
- Active C: `QCP_examples/CAV/verify_20260713_03253910226_p045_triangle_area/verify_20260713_03253910226_p045_triangle_area.c`
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_03253910226_p045_triangle_area/p045_triangle_area_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_03253910226_p045_triangle_area/p045_triangle_area_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_03253910226_p045_triangle_area/p045_triangle_area_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_03253910226_p045_triangle_area -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_03253910226_p045_triangle_area/verify_20260713_03253910226_p045_triangle_area.c --no-exec-info`
- Result: failed before annotation/proof generation.
- Key diagnostic: `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT ... .c:1:9`

The runner-facing source must preserve the original executable text; the active audit script records the expected executable with the original angle-bracket system includes. QCP symexec rejects the first preserved line, `#include <stdbool.h>`, because this parser accepts quoted include strings only.

I tested a temporary include-normalized probe by removing the unused system includes while preserving the function body. That made symexec reach the end and generated no manual obligations, but this is not a valid final candidate because it changes the stripped executable source required by the active audit. The probe-generated target `.v` files were removed to avoid presenting stale artifacts.

Allowed example search checked:

- `QCP_examples/QCP_demos_LLM`
- `QCP_examples/LLM_bench`
- `QCP_examples/stdlib`
- matching `SeparationLogic/examples/...` proof/example trees

No allowed example used angle-bracket includes, and no documented annotation mechanism was found that preserves angle includes for audit while hiding them from QCP symexec.

This is not a manual proof failure and not a contract/program semantic mismatch; symbolic execution cannot start on the preserved runner-facing C source.

Final Result: Fail

## Agent Protocol Violation

- Reason: `agent_declared_fail_without_contract_program_mismatch_blocker`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03253910226_p045_triangle_area/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03253910226_p045_triangle_area/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03253910226_p045_triangle_area/logs/agent_last_message_20260713_032539.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
