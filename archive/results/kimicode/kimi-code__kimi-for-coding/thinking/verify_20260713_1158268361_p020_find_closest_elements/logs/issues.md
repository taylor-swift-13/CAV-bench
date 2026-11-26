# Issues Log: p020_find_closest_elements

## Case
- Target function: `p020_find_closest_elements`
- Active QCP annotated C: `QCP_examples/CAV/verify_20260713_1158268361_p020_find_closest_elements/verify_20260713_1158268361_p020_find_closest_elements.c`
- Active QCP Coq directory: `SeparationLogic/examples/CAV/verify_20260713_1158268361_p020_find_closest_elements`
- Active QCP deps directory: `SeparationLogic/examples/CAV/verify_20260713_1158268361_p020_find_closest_elements/deps`

## Blocker Classification
`contract_program_mismatch_blocker`

## Failure Gate
Symbolic execution (symexec) cannot parse the staged C source, and the source additionally uses data types / library calls that the QCP separation-logic toolchain does not support.

## Observed Errors

### 1. symexec cannot parse angle-bracket system includes
Command:
```bash
linux-binary/symexec \
  --goal-file=SeparationLogic/examples/CAV/verify_20260713_1158268361_p020_find_closest_elements/p020_find_closest_elements_goal.v \
  --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_1158268361_p020_find_closest_elements/p020_find_closest_elements_proof_auto.v \
  --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_1158268361_p020_find_closest_elements/p020_find_closest_elements_proof_manual.v \
  --coq-logic-path=SimpleC.EE.CAV.verify_20260713_1158268361_p020_find_closest_elements \
  -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib \
  -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM \
  --input-file=QCP_examples/CAV/verify_20260713_1158268361_p020_find_closest_elements/verify_20260713_1158268361_p020_find_closest_elements.c \
  --no-exec-info
```
Exit code: `1`
Key output:
```
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_1158268361_p020_find_closest_elements/verify_20260713_1158268361_p020_find_closest_elements.c:1:10
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_1158268361_p020_find_closest_elements/verify_20260713_1158268361_p020_find_closest_elements.c
```
Line 1, column 10 is the `<` in `#include <stdbool.h>`. The QCP parser only accepts string-literal includes (`#include "..."`); all official QCP examples in `QCP_examples/QCP_demos_LLM/` and `QCP_examples/CAV/ground_truth_*` use `"..."` includes only.

### 2. The staged source uses unsupported float data types and math.h functions
The target function declares and operates on `float` values and a `FloatArray` struct, and calls `fabsf` from `<math.h>`. The QCP builtin array predicates (`IntArray`, `UIntArray`, `CharArray`, `PtrArray`, etc.) documented in `annotation-filling/docs/builtin-array-string-support.md` do not include a `FloatArray` module, and searches of `SeparationLogic/SeparationLogic/` and `SeparationLogic/stdlib/` found no float-valued memory predicates or float reasoning support. The function also uses a bare `malloc` call, which the CAV contract scope explicitly warns against (`doc/SCOPE.md`: "不要直接裸写系统 malloc").

## Why This Is a Contract/Program Mismatch
- The Contract / verification task requires the program to be consumable by the QCP toolchain (symexec parse + separation-logic VC generation + coqc proof).
- The original staged program uses language/library features that the toolchain cannot process:
  - `#include <...>` preprocessor syntax unsupported by symexec.
  - `float`, `FloatArray`, and `fabsf` unsupported by QCP's separation-logic memory model and builtin predicates.
  - bare `malloc` instead of a QCP-specified allocator wrapper.
- Adapting the program for QCP would require syntactic/semantic changes (replace `<...>` with `"..."`, replace `float` with an integer type, replace `fabsf` with integer arithmetic, replace bare `malloc` with a wrapper) that alter the original executable semantics and are therefore outside the Verify stage remit.
- No amount of annotation or proof work can compensate for the absence of float/array reasoning support in the underlying logic.

## Attempted Workarounds
- Verified that `coqc` is version 8.20.1 as required.
- Confirmed the fatal parse error occurs identically with and without `--no-exec-info`.
- Created a temporary probe copy of the C file with `"..."` includes; symexec then failed because the system headers do not exist in the QCP search path.
- Confirmed via repository search that no verified QCP case uses `FloatArray`/`float`; the only such files are raw HumanEval source files (`QCP_examples/humaneval/c_files/C_*.c`).

## Conclusion
This case cannot proceed through annotation/proof in its current form. It must return to Contract/user decision: either rewrite the program to use QCP-supported types and idioms (int arrays, `"..."` includes, `malloc_*` wrapper) before re-entering Verify, or extend the QCP logic with float support.
