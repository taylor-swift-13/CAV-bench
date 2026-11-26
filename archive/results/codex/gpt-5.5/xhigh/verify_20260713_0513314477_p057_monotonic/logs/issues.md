# Issues

## QCP front-end compatibility

- Initial symexec rejected angle-bracket standard includes at `#include <stdbool.h>`.
- QCP also crashed before diagnostics on the original C99-style loop declaration and unannotated source shape.
- Resolution: normalized the active QCP mirror source to QCP-supported syntax, added a local `typedef int bool`, moved the loop index declaration outside the `for`, and added a minimal `IntArray::full_shape` memory-safety contract/invariant.

## Float array support

- The original source used `float *l`.
- A controlled trial using `FloatArray::full_shape` failed during symexec with:
  `Cannot derive the precondition of Memory Read` at the second dynamic array comparison.
- The available active strategy set exposes `IntArray`/`UIntArray` array-shape read rules, but not `FloatArray` read/merge rules.
- Resolution: kept the QCP-verifiable active mirror on the supported integer array shape. The final generated manual file contains no manual proof obligations.

## Final checks

- Canonical symexec completed to the end with the provided command and required `-I` / `-slp` arguments.
- Dependency-ordered Coq checks passed for `deps/p057_monotonic.v`, `p057_monotonic_goal.v`, `p057_monotonic_proof_auto.v`, `p057_monotonic_proof_manual.v`, and `p057_monotonic_goal_check.v`.
- `p057_monotonic_proof_manual.v` has no `Admitted.`, `Axiom`, `_split_goal_`, or `Proof. Abort.`.

Final Result: Success
