# Issues

## Entry parser blocker

- Phase: `symexec`
- Command:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0622197834_p037_sort_even/p037_sort_even_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0622197834_p037_sort_even/p037_sort_even_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0622197834_p037_sort_even/p037_sort_even_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0622197834_p037_sort_even -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0622197834_p037_sort_even/verify_20260713_0622197834_p037_sort_even.c --no-exec-info
```

- Error:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0622197834_p037_sort_even/verify_20260713_0622197834_p037_sort_even.c:1:9
```

- Source location:
  `QCP_examples/CAV/verify_20260713_0622197834_p037_sort_even/verify_20260713_0622197834_p037_sort_even.c:1`

## Why this is not repairable inside the allowed boundary

- The parser fails before any function contract, loop invariant, or proof obligation is generated.
- The failing token is the original `#include <stdbool.h>` angle-bracket include.
- The staged case audit script in the active Coq directory enforces executable-token integrity for the C file, so changing angle-bracket includes to quoted includes would violate runner acceptance.
- Official readable references checked during this run use quoted local includes instead of angle-bracket system includes:
  - `QCP_examples/stdlib/string.h`
  - `QCP_examples/QCP_demos_LLM/sortArray.c`
  - `tutorial/T2-4 结构体操作有关的规约标注.md`
  - `tutorial/T4-2 在规约或断言中使用新定义的分离逻辑谓词.md`
- A targeted search over the allowed official example/tutorial scope found no `#include <...>` examples, which is consistent with the parser expecting string-literal includes.

## Classification

- This is **not** a `contract_program_mismatch_blocker`.
- The contract was not reached: the case has no function-level `Require`/`Ensure` contract in the staged C, and `symexec` stops at the first preprocessor line.
- The blocker is a staged-source / QCP-parser incompatibility under the current runner integrity rule.

## Outcome in this run

- No annotation/proof edits were applied because no generated `.v` files could be produced.
- No valid path to `goal.v`, `proof_auto.v`, `proof_manual.v`, or `goal_check.v` generation exists without changing executable C tokens that the runner audit requires to remain unchanged.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0622197834_p037_sort_even/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0622197834_p037_sort_even/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0622197834_p037_sort_even/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_0622197834_p037_sort_even/logs/agent_last_message_20260713_062219.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
