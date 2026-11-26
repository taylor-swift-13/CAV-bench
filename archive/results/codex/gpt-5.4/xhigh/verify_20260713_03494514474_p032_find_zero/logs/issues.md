# Issues

## contract_program_mismatch_blocker

- Failure gate: mandated `linux-binary/symexec` step for this case.
- Command:
  `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_03494514474_p032_find_zero/p032_find_zero_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_03494514474_p032_find_zero/p032_find_zero_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_03494514474_p032_find_zero/p032_find_zero_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_03494514474_p032_find_zero -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_03494514474_p032_find_zero/verify_20260713_03494514474_p032_find_zero.c --no-exec-info`
- Exit code: `1`
- Key error:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_03494514474_p032_find_zero/verify_20260713_03494514474_p032_find_zero.c:1:9`

### Relevant paths

- Active C: `QCP_examples/CAV/verify_20260713_03494514474_p032_find_zero/verify_20260713_03494514474_p032_find_zero.c`
- Active Coq dir: `SeparationLogic/examples/CAV/verify_20260713_03494514474_p032_find_zero`
- Bare spec dep: `SeparationLogic/examples/CAV/verify_20260713_03494514474_p032_find_zero/deps/p032_find_zero.v`

### Observed mismatch

- The runner prompt declares target case/function `p032_find_zero`.
- The active C file is only 13 lines / 285 bytes and contains no `p032_find_zero` symbol.
- The only declaration in the staged executable source is:
  `double he_external_pow(double x, double y) /*@ Require emp Ensure he_pow_spec(x, y, __return) */;`
- Scoped search over the active mirror found no `p032_find_zero` implementation or declaration in the case workspace.

### Why this is a contract/program mismatch blocker

- The original executable program staged in this mirror is not a `p032_find_zero` program. Its semantics are an external `he_external_pow` stub, while the requested verification target is `p032_find_zero`.
- The current audit contract also forbids changing the executable C: `run_audit.sh` checks that the stripped executable tokens remain exactly the current source. Replacing the stub with an actual `p032_find_zero` implementation, or even rewriting the `#include <...>` lines into QCP-compatible quoted includes, would violate the source-integrity gate.
- Because the executable must remain unchanged, this cannot be repaired by annotation, proof, or helper lemmas inside the allowed workspace. The case must be re-staged or returned for Contract/user decision with a mirror whose original program matches the requested target function.

### Additional audit notes

- The staged executable begins with angle-bracket standard includes (`#include <stdbool.h>`, etc.). Under the mandated symexec command, QCP fails before any annotation/proof work begins because the parser expects `#include` string literals.
- Official QCP examples consulted for header staging shape use quoted verification headers and ordinary C function bodies:
  `QCP_examples/LLM_bench/Algorithms/house_robber/house_robber.c`
  `QCP_examples/LLM_bench/Algorithms/zero_one_knapsack/zero_one_knapsack.c`

Final Result: Fail
