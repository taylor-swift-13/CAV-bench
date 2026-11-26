# Issues

## Resolved

- Initial formal symexec failed at `verify_20260623_1904058780_p005_intersperse.c:33` with `Assign Exec fail` on `out[k] = numbers[i];`.
  - Cause: the loop did not expose the initialized prefix of `out` and the remaining undefined suffix.
  - Fix: added contract-preserving `Assert` / `Inv Assert` annotations that split `out` into an initialized `IntArray::full` prefix plus `IntArray::undef_seg` suffix.

- First Coq compile of `p005_intersperse_goal.v` failed with `Cannot find a physical path bound to logical path p005_intersperse`.
  - Cause: unused C annotation import generated a bare `Require Import p005_intersperse`, while staged `deps/` was empty.
  - Fix: removed unused `Extern Coq` / `Import Coq` annotation comments. The preserved function contract and invariants do not reference `intersperse_list`.

- `p005_intersperse_goal_check.v` initially failed because the empty manual proof module missed `proof_of_p005_intersperse_entail_wit_1`, `_3`, `_4`, and `_5`.
  - Fix: added real witness proofs for those four manual entailment obligations in `p005_intersperse_proof_manual.v`.

## References Used

- QCP docs: `.agents/skills/annotation-filling/docs/annotation-rules.md`, `predicate-first-annotation.md`, `common-annotation-errors.md`, `builtin-array-string-support.md`, `array-predicate-selection.md`, `vc-proving/docs/separation-logic-whole-proof-tactics.md`, `final-check/docs/*`.
- QCP examples: `QCP_examples/QCP_demos_LLM/array_cases.c`, `array_auto.c`, `chars.c`.

## Final Status

No contract/program mismatch blocker was found.
