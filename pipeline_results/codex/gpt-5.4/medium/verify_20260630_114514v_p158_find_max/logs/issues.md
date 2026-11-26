# issues

## contract_program_mismatch_blocker

- failure gate: annotation/symexec design blocked before a stable formalization could be completed
- case: `p158_find_max`
- active C path: `QCP_examples/CAV/verify_20260630_114514v_p158_find_max/verify_20260630_114514v_p158_find_max.c`
- active deps path: `SeparationLogic/examples/CAV/verify_20260630_114514v_p158_find_max/deps/p158_find_max.v`
- key symexec error from the original staged contract:
  - `Cannot derive the precondition of function strlen ... verify_20260630_114514v_p158_find_max.c:47:8`
- follow-up diagnosis after refactoring attempts:
  - the function eventually needs to justify the call `strcmp(word, max)` in
    ```c
    if (unique > maxu || (unique == maxu && strcmp(word, max) < 0)) { ... }
    ```
  - the official QCP `strcmp` contract in the staged local `string.h` requires
    `store_string(s1, str1) * store_string(s2, str2)`, so the two string resources must be separable.
  - this program can legitimately call `strcmp` with aliased arguments allowed by the current function contract. A concrete allowed case is:
    - `words_size = 1`
    - `words[0]` points to the empty string `""`
    - then `max = words[0]`, `word = words[0]`, `unique = 0`, `maxu = 0`
    - the guard reduces to `0 > 0 || (0 == 0 && strcmp(word, max) < 0)`, so `strcmp(word, max)` is evaluated with `word == max`
  - for that path, the official `strcmp` contract would require two separated copies of the same `store_string` resource, which is impossible in the linear separation-logic model.
- why this is a real mismatch instead of a missing annotation:
  - the current top-level contract allows empty strings:
    - `valid_string([])` holds
    - `string_length([]) < INT_MAX` holds
  - the original C program semantics allow `strcmp(max, max)` on that input because of the short-circuit condition above.
  - the official library contract for `strcmp` forbids the required aliasing pattern.
  - therefore the staged contract/library environment and the original program semantics are inconsistent on an allowed input.
- why annotation/proof cannot repair it:
  - proving `strcmp(word, max)` still requires the library precondition.
  - strengthening the function precondition to forbid empty strings or pointer aliasing would change the contract.
  - changing the C code to avoid the aliased `strcmp` call would change the program.
  - weakening or replacing the official `strcmp` contract is outside the allowed staged deps boundary.

Final Result: Fail
