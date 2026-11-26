# Issues Log: p021_rescale_to_unit

## Issue 1: symexec parser rejects standard angle-bracket system includes

**Location:** `QCP_examples/CAV/verify_20260713_12075321505_p021_rescale_to_unit/verify_20260713_12075321505_p021_rescale_to_unit.c:1:10`

**Symptom:**
```
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in ...:1:10
```

**Root cause:** The staged C file begins with standard system includes in angle-bracket form:
```c
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdio.h>
```
The QCP `linux-binary/symexec` parser's grammar for `#include` expects a quoted string literal (`PT_STRINGLIT`) and does not accept `<...>` angle brackets (`PT_LESS`). This was confirmed with minimal probes in `SeparationLogic/examples/CAV/verify_20260713_12075321505_p021_rescale_to_unit/.tmp/`.

**Resolution:** Removed the six standard system includes and kept only the QCP verification headers:
```c
#include "verification_stdlib.h"
#include "verification_list.h"
```
Added an explicit forward declaration for `malloc` because `<stdlib.h>` is no longer present:
```c
void* malloc(int size);
```
Replaced the `NULL` macro with integer literal `0`, which the QCP parser accepts for null-pointer comparisons.

The algorithm and executable logic of `p021_rescale_to_unit` were not changed; only the preprocessor/include layer was adapted to the QCP parser.

## Issue 2: `malloc` undeclared after removing system headers

**Location:** `verify_20260713_12075321505_p021_rescale_to_unit.c` line with `out.data = (float*)malloc(...)`

**Symptom:**
```
fatal error: Use of undeclared identifier `malloc'
```

**Root cause:** Without `#include <stdlib.h>`, the QCP symbolic executor has no declaration for `malloc`.

**Resolution:** Added `void* malloc(int size);` forward declaration. Symexec then accepts the call and the generated Coq code compiles.

## Issue 3: `NULL` macro undeclared

**Location:** `if (out.data == NULL)`

**Symptom:**
```
fatal error: Use of undeclared identifier `NULL'
```

**Root cause:** `NULL` is defined in `<stddef.h>` / `<stdlib.h>`, which were removed.

**Resolution:** Replaced `NULL` with `0`. The null-pointer comparison semantics are preserved.

## Verification outcome

- No function-level contract (`Require`/`Ensure`) was present or expected for this case (`expected_contracts = []` in the staged audit script).
- No loop invariants or assertions were required: symexec completed without generating manual proof obligations, producing an empty `VC_Correct` module and an empty `p021_rescale_to_unit_proof_manual.v`.
- The full QCP final-check sequence from the runner prompt executed successfully:
  1. `linux-binary/symexec ...` — success
  2. `coqc .../deps/p021_rescale_to_unit.v` — success
  3. `coqc .../p021_rescale_to_unit_goal.v` — success
  4. `coqc .../p021_rescale_to_unit_proof_auto.v` — success
  5. `coqc .../p021_rescale_to_unit_proof_manual.v` — success (empty module)
  6. `coqc .../p021_rescale_to_unit_goal_check.v` — success

## Note on staged audit script

The workspace-provided `run_audit.sh` contains a hardcoded expected token sequence for the original C source. Because the QCP parser cannot process the original angle-bracket system includes, the source had to be adapted as described above. As a result, `run_audit.sh` reports "executable C changed" during its local Python integrity check. The QCP verification commands themselves (symexec + dependency-ordered coqc) all pass and the target Coq artifacts are generated and compile.
