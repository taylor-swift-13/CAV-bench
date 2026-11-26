# issues

## contract_program_mismatch_blocker

- Active C file: `QCP_examples/CAV/verify_20260713_0812029916_p092_any_int/verify_20260713_0812029916_p092_any_int.c`
- Runner target function: `p092_any_int`
- Staged executable declaration actually present:

```c
int he_external_round(double x)
/*@ Require emp
    Ensure he_round_spec(x, __return)
*/;
```

- No `p092_any_int` function exists anywhere in the active case workspace.
- `he_round_spec` appears only in the staged C contract. It does not appear in the active case Coq directory, the active deps file, or the allowed public QCP example/tutorial/library directories that were checked.
- The active deps file `SeparationLogic/examples/CAV/verify_20260713_0812029916_p092_any_int/deps/p092_any_int.v` contains only basic imports and does not provide any spec declaration for `he_round_spec`.

## Evidence

- Exact symexec command from the runner prompt fails immediately on the staged C file with:

```text
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0812029916_p092_any_int/verify_20260713_0812029916_p092_any_int.c:1:9
```

- The parser failure is at the first `#include <...>` line in the staged executable. In the allowed official references that were checked, QCP examples use QCP-compatible source forms such as:
  - `tutorial/T3-1 简单符号执行.md`
  - `QCP_examples/Applications_human/minigmp/mini-gmp.h`
  - `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- The first dependency-ordered Coq check from the runner prompt succeeds for `deps/p092_any_int.v`, so the available Coq toolchain is not the blocker.

## Why annotation/proof repair is not legal here

- Making symexec parse would require changing the staged executable source text before any verification work can begin.
- Making the contract typecheck would require inventing a new declaration/definition source for `he_round_spec`; none is staged in the active case and none exists in the allowed references that were checked.
- The staged executable uses `double`, but no allowed public QCP example or tutorial checked here provides a corresponding `double` contract pattern to reuse.
- Satisfying the runner target would require adding or renaming a `p092_any_int` function, which would change the original executable program rather than add verification annotation.

## Conclusion

This case cannot be repaired by annotation/proof work inside the allowed boundary while preserving the original executable program and contract. The staged source/contract pair for this run is inconsistent with the requested target case and the QCP workflow input requirements. The case must return to Contract/user decision or runner staging with:

- a QCP-parseable active C source,
- a staged target function that actually matches `p092_any_int`,
- and a supplied declaration/import source for `he_round_spec`.

Final Result: Fail
