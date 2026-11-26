1. `Soundness` — `../mid/humaneval/p071_triangle_area.c:3-6,27`
   The implementation's valid-triangle branch returns `he_external_pow(...)`, but the helper is declared with `Require emp` / `Ensure emp` only. The target function postcondition at `../mid/humaneval/p071_triangle_area.c:10-19` claims `__return * __return == ...` and `0.0f <= __return`, yet no visible contract ties the external call result to square-root semantics. Under the QCP spec-quality rules, the function contract therefore does not soundly characterize the implementation.

2. `Companion spec disconnected from C annotation` — `../mid/humaneval/p071_triangle_area.v:15-23`
   The companion file defines `he_pow_spec` and `triangle_area_spec`, but the C annotation does not import or use those definitions. They do not repair the missing semantic link in the C-level external function contract.
