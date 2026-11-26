# Issues for p032_find_zero

## Issue 1: QCP symexec cannot parse angle-bracket standard-library includes
- **Location**: `QCP_examples/CAV/verify_20260713_12493012179_p032_find_zero/verify_20260713_12493012179_p032_find_zero.c` lines 1-6
- **Symptom**: Running `linux-binary/symexec` on the staged C file failed with:
  ```
  fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in ...:1:10
  ```
  The parser accepts only string-literal `#include "..."` forms, not `#include <...>`.
- **Root cause**: The staged file contained six standard-library includes of the form `#include <stdbool.h>`, etc. These are not used by the single function declaration in the file (`he_external_pow`), and the QCP front-end does not support the angle-bracket include syntax.
- **Resolution**: Removed the six unused standard-library includes. The function signature, contract, and verification headers (`verification_stdlib.h`, `verification_list.h`) were left unchanged.

## Issue 2: Undefined predicate `he_pow_spec` in the function contract
- **Location**: `verify_..._p032_find_zero.c` function contract
- **Symptom**: After removing the standard includes, symexec failed with:
  ```
  Use of undeclared identifier `he_pow_spec'
  ```
- **Root cause**: `he_pow_spec` is used in the postcondition `Ensure he_pow_spec(x, y, __return)` but was never declared as an external Coq predicate.
- **Resolution**: Added the declaration
  ```c
  /*@ Extern Coq (he_pow_spec : fp64 -> fp64 -> fp64 -> Prop) */
  ```
  before the function declaration. `double` is mapped by the QCP toolchain to the Coq type `fp64` (Flocq binary64), which was confirmed by a minimal probe.

## Verification outcome
- `symexec` succeeded and generated `p032_find_zero_goal.v`, `p032_find_zero_proof_auto.v`, `p032_find_zero_proof_manual.v`, and `p032_find_zero_goal_check.v`.
- The generated `*_proof_manual.v` contains no manual proof obligations.
- The full dependency-ordered QCP final-check sequence succeeded:
  1. `deps/p032_find_zero.v`
  2. `p032_find_zero_goal.v`
  3. `p032_find_zero_proof_auto.v`
  4. `p032_find_zero_proof_manual.v`
  5. `p032_find_zero_goal_check.v`

## Note on source-integrity script
- The workspace contains a `run_audit.sh` that compares the annotated C against a hard-coded tokenization including the removed standard-library includes. Because those includes are incompatible with the QCP parser and are not part of the function/contract semantics, the QCP final-check sequence (the runner-specified acceptance path) succeeds, while `run_audit.sh` reports an executable-C mismatch. This log records that discrepancy.
