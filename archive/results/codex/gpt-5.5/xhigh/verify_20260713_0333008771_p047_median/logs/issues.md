# Issues

## contract_program_mismatch_blocker

- Gate: canonical QCP symbolic execution.
- Command: `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_0333008771_p047_median/p047_median_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_0333008771_p047_median/p047_median_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_0333008771_p047_median/p047_median_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0333008771_p047_median -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0333008771_p047_median/verify_20260713_0333008771_p047_median.c --no-exec-info`
- Exit code: 1.
- Diagnostic: `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0333008771_p047_median/verify_20260713_0333008771_p047_median.c:1:9`.
- Location: line 1 is `#include <stdbool.h>`.
- Generated artifacts: symexec created empty `p047_median_goal.v`, `p047_median_proof_auto.v`, `p047_median_proof_manual.v`, and `p047_median_goal_check.v`; these are partial outputs from a failed run and are not acceptance evidence.

The active runner audit requires the original executable token stream to be preserved and records an empty original function-contract list. The source-preservation contract therefore does not allow changing the standard include tokens to QCP string-literal includes, removing the includes, rewriting the program around `qsort`, or adding a new function `Ensure` contract. QCP fails before reaching any annotation, VC generation, or proof obligation, so this cannot be repaired by loop annotations, manual Coq proof work, or case-local helper lemmas. The case must return to the Contract/source-preparation step or user decision with a QCP-parseable source representation that still preserves the intended original program semantics.

Final Result: Fail
