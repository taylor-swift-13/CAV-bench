# Issues

## Blocking issue: symexec parser rejects the staged source before annotation/proof work can start

- Active C file: `QCP_examples/CAV/verify_20260713_03063124550_p019_sort_numbers/verify_20260713_03063124550_p019_sort_numbers.c`
- Required command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_03063124550_p019_sort_numbers/p019_sort_numbers_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_03063124550_p019_sort_numbers/p019_sort_numbers_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_03063124550_p019_sort_numbers/p019_sort_numbers_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_03063124550_p019_sort_numbers -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_03063124550_p019_sort_numbers/verify_20260713_03063124550_p019_sort_numbers.c --no-exec-info`
- Observed failure:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in ...verify_20260713_03063124550_p019_sort_numbers.c:1:9`
- The failure occurs at the first line:
  `#include <stdbool.h>`

## Why this is not repairable inside the allowed edit boundary

- The required source-integrity audit in `SeparationLogic/examples/CAV/verify_20260713_03063124550_p019_sort_numbers/run_audit.sh` enforces that, after stripping comments/QCP annotations, the executable token sequence remains exactly:
  `#include <stdbool.h> #include <stddef.h> #include <stdlib.h> #include <math.h> #include <string.h> #include <stdio.h> #include "verification_stdlib.h" #include "verification_list.h" int strlen ( char * s ) ;`
- Official QCP examples read for comparison use parseable quoted includes instead of these standard angle-bracket includes:
  `QCP_examples/LLM_bench/Engineering/string/strlen.c`
  `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  `QCP_examples/stdlib/string.h`
- Because `symexec` rejects the staged file at the first angle-bracket include, any source edit that would make the file parseable would necessarily change the executable token sequence that `run_audit.sh` requires to remain unchanged.
- Therefore the blocker is a staged-source / parser-compatibility issue, not an annotation/spec/proof issue. No legal edit within the current case workspace can make both conditions true:
  1. `symexec` parses the active C file.
  2. The audit still sees the exact original executable token sequence.

## Additional evidence

- Running `bash SeparationLogic/examples/CAV/verify_20260713_03063124550_p019_sort_numbers/run_audit.sh` fails at the same `symexec` command for the same reason.
- The target generated files were left as empty files after the failed `symexec`, so proof work cannot start meaningfully.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03063124550_p019_sort_numbers/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03063124550_p019_sort_numbers/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03063124550_p019_sort_numbers/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_03063124550_p019_sort_numbers/logs/agent_last_message_20260713_030632.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
