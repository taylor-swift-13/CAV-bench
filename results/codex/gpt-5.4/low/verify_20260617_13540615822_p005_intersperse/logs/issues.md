## Issues

- `symexec` initially failed at `verify_20260617_13540615822_p005_intersperse.c:33` on `out[k] = numbers[i];` because the loop had no invariant describing `out` as a written prefix plus undefined suffix. Fixed by adding a predicate-first loop invariant and one mid-loop `Assert` that maintain `IntArray::full(out@pre, k, outl) * IntArray::undef_seg(out@pre, k, 2 * numbers_size@pre - 1)`.
- Generated `p005_intersperse_goal.v` initially imported bare module `p005_intersperse`, but the staged `deps/` directory for this case is empty. The unused `Extern Coq` / `Import Coq Require Import p005_intersperse` annotations were removed from the C file so the generated Coq files no longer depend on a missing module.
- `goal_check` then exposed missing manual obligations: `p005_intersperse_entail_wit_1`, `p005_intersperse_entail_wit_2`, `p005_intersperse_entail_wit_3`, and `p005_intersperse_return_wit_1`. Added proofs in `p005_intersperse_proof_manual.v` using `IntArray.seg_single`, `IntArray.seg_to_full`, `IntArray.undef_seg_empty`, `cancel`, and pure `Zlength` arithmetic.

- Official references read for this fix:
  `QCP_examples/QCP_demos_LLM/array_cases.c`
  `QCP_examples/LLM_bench/Engineering/string/strcpy.c`
  `QCP_examples/LLM_bench/Engineering/string/strcat.c`

