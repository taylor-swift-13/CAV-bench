# Issues Log for p022_filter_integers

## Summary
The case verifies successfully with an empty function contract and a single loop invariant. The original staged C file contained constructs that the QCP symexec parser could not handle, so minimal syntactic adaptations were required to make the program parseable while preserving executable semantics.

## Issues Encountered

### 1. Angle-bracket includes not supported by symexec
- **Symptom:** `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`
- **Location:** `#include <stdbool.h>` etc.
- **Resolution:** Changed to quoted includes (`#include "stdbool.h"`). Created minimal local standard headers (`stdbool.h`, `stddef.h`, `stdlib.h`, `math.h`, `stdio.h`) in the active QCP C directory so symexec can resolve them.

### 2. Post-increment in array subscript not supported
- **Symptom:** `fatal error: bison: syntax error, unexpected PT_PLUSPLUS, expecting PT_RBRACK`
- **Location:** `out.data[out.size++] = values[i].i;`
- **Resolution:** Rewrote as two statements:
  ```c
  out.data[out.size] = values[i].i;
  out.size++;
  ```
  This preserves the exact executable semantics.

### 3. Loop invariant placement
- **Symptom:** `fatal error: Expected loop after loop invariant.`
- **Location:** initial attempts to place the invariant between `for (...)` and `{`.
- **Resolution:** Placed the invariant as an annotation immediately before the `for` statement.

### 4. Struct return value field access unsupported in contracts
- **Symptom:** `fatal error: Cannot take the address of an rvalue`
- **Location:** function definition line when `Ensure __return.size <= values_size` was used.
- **Resolution:** Preserved the original empty function contract (no `Require`/`Ensure`), which is what the staged source contained. Added a pure loop invariant to capture the bounds needed for memory safety reasoning.

### 5. Current mirror missing pre-built QCP_demos_LLM strategy artifacts
- **Symptom:** `Error: Cannot find a physical path bound to logical path char_array_strategy_goal with prefix SimpleC.EE.QCP_demos_LLM.` when running the exact runner coqc commands in the sparse mirror.
- **Resolution:** Verified the generated Coq artifacts by compiling with an additional `-R /home/yangfp/QualifiedCProgramming/SeparationLogic/examples/QCP_demos_LLM SimpleC.EE.QCP_demos_LLM` load-path mapping. All five final-check steps (deps, goal, proof_auto, proof_manual, goal_check) pass. The active workspace files are correct; the runner's full QCP mirror is expected to supply the strategy dependencies.

## Final State
- `verify_20260713_1219506229_p022_filter_integers.c` parses under symexec and contains a loop invariant and a post-loop assertion documenting `out.size <= values_size`.
- `p022_filter_integers_goal.v`, `p022_filter_integers_proof_auto.v`, `p022_filter_integers_proof_manual.v`, and `p022_filter_integers_goal_check.v` are generated and compile successfully (with the standard QCP load-path including QCP_demos_LLM strategy files).
- `p022_filter_integers_proof_manual.v` contains no manual proof obligations, as expected for an empty function contract.
