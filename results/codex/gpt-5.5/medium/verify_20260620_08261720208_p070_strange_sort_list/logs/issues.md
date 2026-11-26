# Issues

- Initial symexec failed at the first copy loop with `Lack of assertions in some paths for the loop`.
  - Resolution: added predicate-first loop invariants for the copy loop and output construction loop, plus a `where l = input_l` annotation for `sort_int_array`.
- VC checking then found missing non-null allocation facts in `return_wit_1`, `partial_solve_wit_6_pure`, and `partial_solve_wit_11_pure`.
  - Resolution: preserved `out != 0`, `data != 0`, and `sorted != 0` through the loop invariants/assertions and added a final assertion after freeing the temporary sorted array.
- Manual proof needed list arithmetic facts for `strange_output_prefix` and output length.
  - Resolution: proved those facts locally inside the relevant witness proofs, without modifying the read-only staged dependency spec and without leaving helper lemmas in `proof_manual.v`.

References used: `QCP_examples/QCP_demos_LLM/array_cases.c`, `QCP_examples/QCP_demos_LLM/sortArray.c`, `QCP_examples/QCP_demos_LLM/sortArray2.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`.

Final Result: Success
