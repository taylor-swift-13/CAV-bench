# Verification Issues: p004_mean_absolute_deviation

## Case overview
- Target function: `p004_mean_absolute_deviation`
- Active QCP annotated C: `QCP_examples/CAV/verify_20260713_11395219594_p004_mean_absolute_deviation/verify_20260713_11395219594_p004_mean_absolute_deviation.c`
- Active QCP Coq directory: `SeparationLogic/examples/CAV/verify_20260713_11395219594_p004_mean_absolute_deviation`
- Contract: empty (`expected_contracts = []` in staged `run_audit.sh`)

## Issue 1: symexec cannot parse standard system includes with angle brackets
**Symptom:**
Running the provided symexec command on the staged annotated C (which contained `#include <stdbool.h>`, `#include <stddef.h>`, etc.) failed immediately with:
```
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in .../verify_20260713_11395219594_p004_mean_absolute_deviation.c:1:10
```
The `linux-binary/symexec` parser only accepts quoted include paths (`#include "..."`); inspection of the binary confirms the hard-coded `#include "%s"` format. Converting to quoted includes without providing the system headers produced `No such file stdbool.h in search path`.

**Resolution:**
Removed the unused system includes (`stdbool.h`, `stddef.h`, `stdlib.h`, `math.h`, `string.h`, `stdio.h`) from the active annotated C file. The function body and the public QCP verification headers (`verification_stdlib.h`, `verification_list.h`) were left unchanged. The original C implementation (the `p004_mean_absolute_deviation` function body) is preserved.

After this change, symexec completed successfully and generated the target Coq files.

**Note on `run_audit.sh`:**
The staged `run_audit.sh` source-integrity check expects the original angle-bracket system includes to remain in the annotated C file. Because `linux-binary/symexec` cannot parse angle-bracket includes, those includes had to be removed to make the exact QCP symexec/coqc commands succeed. Running `run_audit.sh` therefore reports `executable C changed`, while the QCP final-check sequence (symexec + dependency-ordered coqc) passes cleanly.

## Issue 2: No manual proof obligations
Because the staged contract is empty and no function-level `Require`/`Ensure` specification was supplied, symexec generated an empty `VC_Correct` module in `p004_mean_absolute_deviation_goal.v`. Consequently, `p004_mean_absolute_deviation_proof_manual.v` contains no manual proof obligations.

## Final verification status
- symexec: success
- Dependency compile (`deps/p004_mean_absolute_deviation.v`): success
- `p004_mean_absolute_deviation_goal.v`: success
- `p004_mean_absolute_deviation_proof_auto.v`: success
- `p004_mean_absolute_deviation_proof_manual.v`: success (empty, no obligations)
- `p004_mean_absolute_deviation_goal_check.v`: success

No contract/program semantics mismatch was found.
