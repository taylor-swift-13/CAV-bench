# Issues

## contract_program_mismatch_blocker

Gate: canonical QCP symbolic execution before VC generation.

Command, run from `QualifiedCProgramming`:

```bash
linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_04305925483_p057_monotonic/p057_monotonic_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_04305925483_p057_monotonic/p057_monotonic_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_04305925483_p057_monotonic/p057_monotonic_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_04305925483_p057_monotonic -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_04305925483_p057_monotonic/verify_20260713_04305925483_p057_monotonic.c --no-exec-info
```

Observed result:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_04305925483_p057_monotonic/verify_20260713_04305925483_p057_monotonic.c:1:9
```

The runner audit for this active case requires the executable C token stream to remain exactly the original file and requires the original function contract set to remain empty. The exact original file starts with angle-bracket system includes such as `#include <stdbool.h>`, but the canonical QCP parser rejects angle-bracket includes before annotation or proof work can begin.

I tested the local parser workaround path in the active QCP mirror: removing unsupported system includes and adding a local `bool` shim lets parsing continue, but that changes the executable token stream and would be rejected by the case audit. Adding a normal QCP `Require` / `Ensure` contract is also rejected by the audit because the staged original contract set is empty. With a shape-only contract, QCP then fails on `float *` reads because the available array-shape strategies in the allowed QCP demo headers cover `IntArray` and `UIntArray`, not `float *`.

Why this cannot be fixed by annotation/proof only: the first blocking failure is in parsing the preserved original executable, before QCP accepts annotations or generates any VC. The changes needed to reach annotation/proof checking either alter the preserved executable token stream or introduce a function contract where the audit requires none. Therefore this case must return to Contract/user decision for either a QCP-parseable staged C surface or an explicitly approved contract/executable compatibility adjustment.

Final Result: Fail
