# Issues

- Symexec initially failed at `verify_20260630_16103119180_p130_tri.c:76` with `Cannot derive the precondition of Memory Read`.
  - Cause: the loop had no invariant exposing the initialized `data[0..i)` prefix needed to read `data[i - 1]` and `data[i - 2]`.
  - Fix: added a predicate-first loop invariant using `IntArray::seg(data, 0, i, l)` and `IntArray::undef_seg(data, i, n0 + 1)`, plus prefix facts tying `l` to `tri_sequence(n0)`.

- First invariant attempt failed symexec at loop entry with `cannot find the program variable out ... in assertion`.
  - Cause: the proposed invariant used local `out@pre` / `data@pre` for locals that were not available in that assertion context.
  - Fix: removed those local `@pre` references and used current pointer values in the array predicates.

- `p130_tri_goal_check.v` initially failed because manual proof fields were missing, first at `proof_of_p130_tri_safety_wit_18`.
  - Missing manual proofs: `safety_wit_18`, `safety_wit_21`, `safety_wit_22`, `entail_wit_1`, `entail_wit_2_1`, `entail_wit_2_2`, `return_wit_1`, `return_wit_2`.
  - Fix: added real manual proofs for those eight witnesses in `p130_tri_proof_manual.v`.

- Related examples used: `QCP_examples/QCP_demos_LLM/array_cases.c`, `QCP_examples/QCP_demos_LLM/sum.c`, `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`, and `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`.

Final Result: Success
