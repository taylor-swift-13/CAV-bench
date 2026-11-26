# Issues

- Initial symexec failed at `#include <stdbool.h>` because this QCP parser accepts quoted include directives, not angle-bracket system includes. The active verification mirror disables the unused system includes and keeps the QCP verification headers.
- Symexec then failed because `he_pow_spec` was not declared to QCP. Added an annotation-level external Coq declaration with the type reported by QCP for `double`: `fp64 -> fp64 -> fp64 -> Prop`.
- The generated manual proof file is empty, so there were no manual VC obligations to prove.

Final checks passed:

- canonical symexec command from the prompt
- dependency `deps/p032_find_zero.v`
- `p032_find_zero_goal.v`
- `p032_find_zero_proof_auto.v`
- `p032_find_zero_proof_manual.v`
- `p032_find_zero_goal_check.v`
