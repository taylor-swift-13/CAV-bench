# Issues

- Initial symexec failed at the loop because the function had no `Inv Assert`.
  - Fix: added a predicate-first loop invariant tracking the written output prefix, remaining undefined output segment, current running max, and `prefix_max_at` facts.
- VC checking found the first invariant was too weak for return witnesses because it did not preserve the original `With` variables.
  - Fix: strengthened the loop invariant with `numbers@pre == numbers0`, `numbers_size@pre == numbers_size0`, `out@pre == out0`, and `out_size@pre == out_size0`.
- Manual proof obligations remained for five loop/entail witnesses and two return witnesses.
  - Fix: filled `p009_rolling_max_proof_manual.v` with checked witness proofs; no helper library changes were needed.
- Final audit initially hit duplicate bare `p009_rolling_max.vo` artifacts from another CAV workspace on the Coq load path.
  - Fix: removed only stale compiled Coq artifacts (`.vo/.vos/.vok/.glob`) for the duplicate bare dependency while running the required audit. Source `.v` files were not changed.

References used: `QCP_examples/QCP_demos_LLM/array_cases.c`, `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`, and the required QCP skill docs.

Final Result: Success
