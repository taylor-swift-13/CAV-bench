# Issues

## Source-integrity vs symexec parser blocker

- Symexec on the required active source file failed immediately with:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`
  at `QCP_examples/CAV/verify_20260713_041240691_p037_sort_even/verify_20260713_041240691_p037_sort_even.c:1:9`.
- The failing token is the original standard-header form `#include <...>`. QCP's parser accepted only the quote form `#include "..."` for this case.
- I tested a minimal parsing shim by temporarily rewriting those six standard includes to the quote form and adding local stub headers in the active C mirror. Under that temporary shim:
  - the exact required `linux-binary/symexec ... --input-file=...verify_20260713_041240691_p037_sort_even.c --no-exec-info` command completed;
  - it generated `p037_sort_even_goal.v`, `p037_sort_even_proof_auto.v`, `p037_sort_even_proof_manual.v`, and `p037_sort_even_goal_check.v`;
  - `p037_sort_even_goal.v` contained no case-specific manual witnesses, and `p037_sort_even_proof_manual.v` was empty.
- That shim cannot be kept. The current case's read-only runner audit in `SeparationLogic/examples/CAV/verify_20260713_041240691_p037_sort_even/run_audit.sh` token-checks the executable C and rejects the quote-form includes with:
  `[audit] FAIL: executable C changed`.
- I restored the active C file to the original executable form after confirming the conflict.

## Secondary Coq check failure under the temporary shim

- After the temporary shim generated the target `.v` files, the exact required deps compile command succeeded:
  `cd SeparationLogic && coqc ... examples/CAV/verify_20260713_041240691_p037_sort_even/deps/p037_sort_even.v`
- The next exact required command for `p037_sort_even_goal.v` failed with:
  `Error: Cannot find a physical path bound to logical path ListLib with prefix AUXLib.`
- This happened even though `SeparationLogic/auxlibs/ListLib.v` exists in the checkout.

## Assessment

- The blocker here is not a `contract_program_mismatch_blocker`.
- The active executable source that the runner requires cannot be symexec'd by the current parser as-is, and the only successful parse path I found is rejected by the runner's own source-integrity audit.
- Because runner acceptance cannot be reached under the current constraints, I did not record a misleading success/fail final result line.

## Relevant references read

- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/LLM_bench/Algorithms/discretize/discretize.c`
- `QCP_examples/LLM_bench/Algorithms/sort_point/sort_point.c`
- `tutorial/T2-4 结构体操作有关的规约标注.md`
- `tutorial/T4-2 在规约或断言中使用新定义的分离逻辑谓词.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_041240691_p037_sort_even/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_041240691_p037_sort_even/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_041240691_p037_sort_even/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_041240691_p037_sort_even/logs/agent_last_message_20260713_041240.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
