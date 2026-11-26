# Issues

## contract_program_mismatch_blocker

- Failure gate: active staged program does not contain the target function `p071_triangle_area`.
- Target function from runner prompt: `p071_triangle_area`
- Active C path: `QCP_examples/CAV/verify_20260713_0624407277_p071_triangle_area/verify_20260713_0624407277_p071_triangle_area.c`
- Active deps path: `SeparationLogic/examples/CAV/verify_20260713_0624407277_p071_triangle_area/deps/p071_triangle_area.v`

### Evidence

1. The staged C file is only 13 lines long and contains system-header includes plus a declaration of `he_external_pow`; it contains no declaration or definition of `p071_triangle_area`.
2. A search restricted to the active staged C workspace found only:
   - `QCP_examples/CAV/verify_20260713_0624407277_p071_triangle_area/verify_20260713_0624407277_p071_triangle_area.c:10:double he_external_pow(double x, double y)`
3. The active Coq case directory contains only the bare dep file and no generated target files before symexec:
   - `SeparationLogic/examples/CAV/verify_20260713_0624407277_p071_triangle_area/deps/p071_triangle_area.v`
4. Running the required symexec command from the runner prompt fails immediately:

```text
Start to symbolic execution on program : QCP_examples/CAV/verify_20260713_0624407277_p071_triangle_area/verify_20260713_0624407277_p071_triangle_area.c
fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in QCP_examples/CAV/verify_20260713_0624407277_p071_triangle_area/verify_20260713_0624407277_p071_triangle_area.c:1:9
```

### Why this cannot be repaired in Verify

- The verify phase may add or adjust verification annotation and proof artifacts, but it must preserve the original executable program semantics.
- Even if the parser-facing include problem were cleaned up, the staged program still does not define the requested target function `p071_triangle_area`.
- Creating a new `p071_triangle_area` implementation or renaming `he_external_pow` would invent or alter the program itself, which is outside the allowed verify-phase repair scope.
- Therefore this case must return to Contract/user/runner decision for a corrected staged program/spec pair.

Final Result: Fail
