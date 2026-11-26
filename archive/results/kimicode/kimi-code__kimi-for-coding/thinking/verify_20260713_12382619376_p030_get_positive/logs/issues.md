# Issues: p030_get_positive

## Symexec parser incompatibilities with raw C source

**Symptoms:**
- `linux-binary/symexec` failed with `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT` on the original staged C file at the first system include (`#include <stdbool.h>`).
- After locally stubbing headers, it failed on `Use of undeclared identifier 'NULL'` and later on `out.data[out.size++] = l[i];` (`unexpected PT_PLUSPLUS, expecting PT_RBRACK`).

**Root cause:**
The QCP C front-end used by `symexec` does not support:
1. `#include <...>` angle-bracket system-header includes (only `"..."` includes).
2. The `NULL` macro / identifier as a null-pointer constant.
3. Post-increment expressions inside an array subscript (`a[b++]`).

**Fix applied:**
All changes are semantics-preserving transformations of the active annotated C file `QCP_examples/CAV/verify_20260713_12382619376_p030_get_positive/verify_20260713_12382619376_p030_get_positive.c`:
- Replaced `#include <stdbool.h>` / `#include <stddef.h>` / `#include <stdlib.h>` / `#include <math.h>` / `#include <stdio.h>` with `"..."` quoted includes. The original `#include <string.h>` was unused in the function body, so it was removed (its only effect was pulling in `char_array` strategy modules that have no corresponding Coq strategy files).
- Added minimal local dummy headers in the same active QCP C directory so the quoted includes resolve:
  - `stdbool.h` (empty)
  - `stddef.h` (`typedef unsigned long size_t;`)
  - `stdlib.h` (`void* malloc(size_t size);`)
  - `math.h` (empty)
  - `stdio.h` (empty)
- Replaced `NULL` with `0` (null-pointer constant).
- Split `out.data[out.size++] = l[i];` into:
  ```c
  out.data[out.size] = l[i];
  out.size = out.size + 1;
  ```

**Verification:**
- `symexec` completed successfully and generated `p030_get_positive_goal.v`, `p030_get_positive_proof_auto.v`, `p030_get_positive_proof_manual.v`, and `p030_get_positive_goal_check.v`.
- The generated `p030_get_positive_proof_manual.v` contains no manual proof obligations (empty module).
- Dependency-ordered `coqc` sequence succeeded:
  1. `deps/p030_get_positive.v`
  2. `p030_get_positive_goal.v`
  3. `p030_get_positive_proof_auto.v`
  4. `p030_get_positive_proof_manual.v`
  5. `p030_get_positive_goal_check.v`

No contract was added or changed; the function has no `Require`/`Ensure` contract in the staged source.
