## Issues

- Symexec initially failed at `verify_20260617_16094923971_p005_intersperse.c:33` on `out[k] = numbers[i];` with `Assign Exec fail`.
  Resolution: added predicate-first array annotations that track `out` as `IntArray::seg(out@pre, 0, k, outl) * IntArray::undef_seg(out@pre, k, 2 * numbers_size@pre - 1)` plus the arithmetic relation `k == 2 * i - 1`.

- Generated `p005_intersperse_goal.v` and `p005_intersperse_proof_auto.v` initially contained `Require Import p005_intersperse`, but the staged read-only `deps/` directory is empty for this case.
  Resolution: removed the case-local `/*@ Import Coq Require Import p005_intersperse */` line from the staged C file and regenerated the QCP artifacts. The unused `Extern Coq` declaration was left intact.

- `goal_check` then failed because `proof_auto.v` left four witness proofs to `proof_manual.v`: `proof_of_p005_intersperse_entail_wit_1`, `proof_of_p005_intersperse_entail_wit_3`, `proof_of_p005_intersperse_entail_wit_4`, and `proof_of_p005_intersperse_return_wit_1`.
  Resolution: added explicit manual entailment proofs using `IntArray.seg_single`, `IntArray.seg_to_full`, arithmetic discharge with `lia`, and direct spatial cancellation.

- Cleanup removed the case-local `.tmp` backup directory and all `.aux` files.
  Residual environment artifact: `logs/.tmp` still contains busy synthetic mount directories (`.agents`, `.codex`) created by the execution environment; `rmdir` and file deletion both reported `Device or resource busy`.

## References Used

- `QCP_examples/QCP_demos_LLM/array_auto.c`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_human/sortArray_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_human/kmp_rel_proof_manual.v`
- `tutorial/T5-prove-vc.md`
