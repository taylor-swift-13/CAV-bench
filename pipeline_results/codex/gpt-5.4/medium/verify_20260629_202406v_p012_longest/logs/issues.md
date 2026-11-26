## Issues

### 1. Initial symexec failure at `strlen(strings[i])`

- Symptom:
  `Cannot derive the precondition of function strlen` at `verify_20260629_202406v_p012_longest.c:54`.
- Fix:
  Added loop annotation plus a pre-call `Assert` that splits `CharPtrArray2::full` at index `i` and derives
  `store_string row_ptr (sublist ...)`, `valid_string (sublist ...)`, and `string_length (sublist ...) < INT_MAX`.
- Result:
  `symexec` now reaches the end of `p012_longest` and regenerates all target `.v` files.

### 2. Compile-path issue for `string_lib`

- Symptom:
  generated `p012_longest_goal.v` imported `SimpleC.StdLib.string_lib`, but the case-local `coqc` load path from the runner prompt does not bind `SimpleC.StdLib`.
- Fix:
  Repointed the C/header `Import Coq` lines to a case-local module
  `SimpleC.EE.CAV.verify_20260629_202406v_p012_longest.string_lib`
  and added
  `SeparationLogic/examples/CAV/verify_20260629_202406v_p012_longest/string_lib.v`
  with the minimal definitions needed by this case.
- Result:
  `string_lib.v`, `deps/p012_longest.v`, `p012_longest_goal.v`, `p012_longest_proof_auto.v`, and `p012_longest_proof_manual.v` compile.

### 3. Confirmed blocker: `p012_longest_return_wit_1`

- Gate:
  `coqc ... p012_longest_goal_check.v`
- Error:
  `The field proof_of_p012_longest_entail_wit_2 is missing ...`
  After inspection of `p012_longest_goal.v`, the real blocking witness is
  `p012_longest_return_wit_1`.
- Why this is a blocker:
  The generated return witness requires proving either:
  - `strings_size_pre = 0 /\ out = p012_longest_empty`, or
  - `exists row_ptr i, first_longest_index_12 rows i /\ out = row_ptr /\ ...`
    together with the array hole/resource at index `i`.

  But under the fixed read-only spec artifacts for this case:
  - the pure model only tracks `rows : list (list Z)`;
  - there is no ghost list of pointer values corresponding to `strings`;
  - the only array-hole resource available is `CharPtrArray2::missing_i`.

  During the loop, one must simultaneously:
  - preserve the previously chosen best pointer stored in `out`, and
  - access `strings[i]` for later iterations.

  With only the read-only `CharPtrArray2::{full, missing_i}` interface, there is no stable way to carry pointer identity for the old best candidate across iterations while also re-opening later indices, unless one of the following changes is allowed:
  - change the executable to materialize `strings[i]` into a persistent program variable;
  - extend the read-only formal spec/deps with additional pointer-tracking ghost state or a multi-hole predicate;
  - change the contract/postcondition shape.

  Under the runner constraints for this case, none of those are permitted.

### 4. qcp-mcp limitation

- The official `annotation-checking` gate requires `qcp-mcp`.
- In this environment I could not run a live `qcp-mcp` session; annotation iteration was validated by repeated `symexec` instead.

contract_program_mismatch_blocker:
- witness/theorem: `p012_longest_return_wit_1`
- affected paths:
  - `QCP_examples/CAV/verify_20260629_202406v_p012_longest/verify_20260629_202406v_p012_longest.c`
  - `SeparationLogic/examples/CAV/verify_20260629_202406v_p012_longest/deps/p012_longest.v`
  - `SeparationLogic/examples/CAV/verify_20260629_202406v_p012_longest/p012_longest_goal.v`
- reason:
  The fixed contract/spec layer requires returning the actual first-longest pointer, but the fixed read-only spec artifacts do not expose enough persistent pointer-identity state to carry that fact through the loop under the allowed workflow boundaries.

Final Result: Fail
