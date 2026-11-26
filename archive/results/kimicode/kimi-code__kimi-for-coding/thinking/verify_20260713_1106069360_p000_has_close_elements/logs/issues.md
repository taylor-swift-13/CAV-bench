# Issues Log: p000_has_close_elements

## Case Information
- Target function: `p000_has_close_elements`
- Active QCP annotated C: `QCP_examples/CAV/verify_20260713_1106069360_p000_has_close_elements/verify_20260713_1106069360_p000_has_close_elements.c`
- Active QCP Coq directory: `SeparationLogic/examples/CAV/verify_20260713_1106069360_p000_has_close_elements`
- Active QCP deps directory: `SeparationLogic/examples/CAV/verify_20260713_1106069360_p000_has_close_elements/deps`
- Active QCP logs directory: `SeparationLogic/examples/CAV/verify_20260713_1106069360_p000_has_close_elements/logs`

## Issue: QCP Frontend Cannot Parse Original C Program

### Phenomenon
Running the QCP `symexec` command on the staged annotated C file immediately fails with a bison parser error on the first system include:

```
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_1106069360_p000_has_close_elements/verify_20260713_1106069360_p000_has_close_elements.c:1:10
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_1106069360_p000_has_close_elements/verify_20260713_1106069360_p000_has_close_elements.c
```

The failing line is:
```c
#include <stdbool.h>
```

### Root Cause
The QCP C front-end (sac_c_parser / symexec) does not accept the standard C `#include <header.h>` syntax for system headers. It expects a string literal (quoted include) after `#include`. This was confirmed with minimal reproductions:

- `#include <stdbool.h>` → `unexpected PT_LESS, expecting PT_STRINGLIT`
- `#include "stdbool.h"` → parses the include syntax, but then fails because QCP does not ship a `stdbool.h` stub.

Additional tests showed the front-end also rejects `#define` macros (`Unrecognized character: '#'`), so preprocessor-based workarounds are not possible.

The staged original program uses:
```c
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdio.h>
```
and defines the target function with return type `bool`, returning `true`/`false`. These are valid standard C but are not parseable by the QCP verifier.

### Attempted Fixes
1. **Quoted includes**: Changing `#include <stdbool.h>` to `#include "stdbool.h"` allows the parser to continue, but then it cannot locate `stdbool.h` in QCP's search path. More importantly, this modifies the executable C token sequence and would violate the runner's source-integrity gate (run_audit.sh expects the original `<...>` form).
2. **System include path**: Passing `-I/usr/include` does not help because the parser fails before searching for the file.
3. **Macro indirection**: `#define STDBOOL "stdbool.h"` followed by `#include STDBOOL` fails because `#define` is not recognized.
4. **Alternative symexec binaries**: Tested `/home/yangfp/QualifiedCProgramming/linux-binary/symexec`, `/home/yangfp/QCIP/linux-binary/symexec`, and `/home/yangfp/sac_c_parser/test/build/symexec`; all exhibit the same angle-bracket parsing limitation.

### Why This Is a Blocker
The runner acceptance gate (`run_audit.sh`) hardcodes an `expected_executable` that preserves the original `#include <stdbool.h>` etc. and the `bool` return type with `true`/`false` literals. Any modification to make the file QCP-parseable (e.g., replacing `<...>` with `"..."`, removing system includes, or changing `bool`/`true`/`false` to `int`/`0`/`1`) changes the executable C and fails the audit.

Because the QCP verifier cannot parse the original program as staged, it is impossible to generate VCs, let alone discharge any proof obligations, while preserving the original executable program.

### Classification: contract_program_mismatch_blocker
- **Contract gate**: Function signature/executable contract uses C standard `bool` and system headers (`stdbool.h`), which the QCP verification toolchain cannot consume.
- **Original program semantics**: The program returns a boolean indicating whether any two distinct elements are closer than `threshold`.
- **Conflict**: The original program's choice of `bool` return type and its dependency on `<stdbool.h>` is incompatible with QCP's parsing contract. The only known remediation (documented in `QCP_examples/humaneval/IntArrayClaude/INTARRAY_VERIFICATION_PROGRESS.md`) is to change the return type to `int` and use `0`/`1`, which alters the executable program and violates runner acceptance.
- **Conclusion**: This cannot be repaired by annotation, proof, or final-check work. The case must return to the Contract/user stage for a decision on whether to rewrite the source to be QCP-compatible.

## References
- Repo-level verify skill: `/home/yangfp/CAV/2.0.4/CAV-bench/skills/verify/SKILL.md`
- QCP annotation-filling skill: `/home/yangfp/QualifiedCProgramming/.agents/skills/annotation-filling/SKILL.md`
- QCP annotation-checking skill: `/home/yangfp/QualifiedCProgramming/.agents/skills/annotation-checking/SKILL.md`
- Humaneval note confirming the limitation: `/home/yangfp/QualifiedCProgramming/QCP_examples/humaneval/IntArrayClaude/INTARRAY_VERIFICATION_PROGRESS.md`
