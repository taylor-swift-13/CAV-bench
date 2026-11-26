# Issues

- Symexec initially failed before annotation parsing because the staged C file used unused angle-bracket standard includes. QCP reported `unexpected PT_LESS, expecting PT_STRINGLIT` at line 1. Removed the unused standard includes and kept the original function body unchanged.
- Added a bounded exact contract for `n <= 10`; the bound is needed because the implementation multiplies a signed `int` by 10 and would overflow for larger `n`.
- Added a loop invariant enumerating the exact `out` value for loop indices `2..10`. Canonical symexec then reached the function end.
- Fresh symexec produced no manual obligations; `p083_starts_one_ends_proof_manual.v` contains only generated import/scope boilerplate.

References read: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/array_auto.c`, `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c`, `SeparationLogic/examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray_lib.v`.

Final Result: Success
