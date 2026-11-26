## Issues

1. Symexec initially failed on the loop with:
   `Error: Lack of assertions in some paths for the loop!`
   at `QCP_examples/CAV/verify_20260703_01071332748_p023_strlen/verify_20260703_01071332748_p023_strlen.c:33:4`.
   Fix:
   added a loop `Inv Assert` before `while (1)` that preserves the fixed contract facts, `0 <= i <= n`, the processed-prefix nonzero property, `str == str@pre`, and `CharArray::full(str@pre, n + 1, app(l, cons(0, nil)))`.
   Reference used:
   `QCP_examples/LLM_bench/Engineering/string/strlen.c`
   and `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v`.

2. `goal_check.v` first failed because the generated `proof_auto.v` did not provide:
   `proof_of_p023_strlen_entail_wit_2`
   and
   `proof_of_p023_strlen_return_wit_1`.
   Fix:
   filled `SeparationLogic/examples/CAV/verify_20260703_01071332748_p023_strlen/p023_strlen_proof_manual.v`
   with witness proofs adapted from the official `strlen` proof pattern, using `app_Znth1/app_Znth2` to relate the trailing NUL with the nonzero-prefix invariant.

3. Cleanup note:
   case-local `.tmp` scratch and all case `.aux` files were deleted.
   `SeparationLogic/examples/CAV/verify_20260703_01071332748_p023_strlen/logs/.tmp`
   could not be removed because the environment reports `Device or resource busy`; it appears to be a system-managed mount point rather than a case artifact file.
