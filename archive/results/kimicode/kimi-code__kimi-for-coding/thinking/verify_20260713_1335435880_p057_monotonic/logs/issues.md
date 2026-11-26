# Verification Issues: p057_monotonic

## Case
- Function: `p057_monotonic`
- Active C: `QCP_examples/CAV/verify_20260713_1335435880_p057_monotonic/verify_20260713_1335435880_p057_monotonic.c`
- Active Coq dir: `SeparationLogic/examples/CAV/verify_20260713_1335435880_p057_monotonic`
- Active deps: `SeparationLogic/examples/CAV/verify_20260713_1335435880_p057_monotonic/deps/p057_monotonic.v`

## Observed blockers

### 1. No function contract in the staged source
The active C file contains no `Require`/`Ensure` function contract and the staged bare spec dependency `deps/p057_monotonic.v` is empty (only `Require Import` boilerplate). Running `symexec` on the unannotated source produces a segmentation fault (exit code 139), because the QCP symbolic-execution engine cannot generate verification conditions for a function without a contract.

### 2. `bool` return type is not recognized by the QCP parser
The original program uses C99 `bool` from `<stdbool.h>`. The `symexec` wrapper strips the angle-bracket system include, and the parser then fails with:

```
bison: syntax error, unexpected PT_IDENT, expecting PT_SEMI in /tmp/symexec_stripped_*.c:13:19
```

at the function signature `bool p057_monotonic(...)`. Adding `typedef int bool;` to a non-special header or to the C file fixes parsing, but placing it in `verification_stdlib.h` does not work because `verification_*.h` headers are treated as annotation-only files by the parser. Any other location changes the original executable token sequence, which violates the preservation requirement enforced by `run_audit.sh`.

### 3. `float*` array has no QCP array predicate
The function reads `l[i]` and `l[i-1]` from a `float*` array. The active examples/stdlib only provide `IntArray::full`, `UIntArray::full`, `CharArray::full`, and `PtrArray::full` predicates; there is no `FloatArray::full` or other float-element heap assertion. Using `IntArray::full` or `PtrArray::full` on the `float*` pointer fails with:

```
Cannot derive the precondition of Memory Read.
```

Defining a custom predicate would require adding Coq definitions *and* strategy rules in a folder already mapped by `-slp`, which is outside the active writable boundary.

### 4. Preservation constraints prevent fixes
- `run_audit.sh` hardcodes `expected_contracts = []` and the exact original executable token sequence, so adding a contract or changing `float*`/`bool` would fail the source-integrity check.
- The repository read/write boundary forbids modifying repo-level QCP sources (e.g., `linux-binary/symexec`, global `QCP_examples/QCP_demos_LLM/*`) to inject a `bool` typedef or a float-array predicate.

## Conclusion
The staged contract is empty and the original program uses types (`float` array, `bool` return) that the QCP toolchain cannot verify under the required preservation constraints. Adding the missing contract or workarounds would modify either the function contract or the executable program, which the runner’s acceptance explicitly forbids. Therefore this case cannot be completed by annotation/proof alone and must return to Contract/user decision.

`contract_program_mismatch_blocker`
