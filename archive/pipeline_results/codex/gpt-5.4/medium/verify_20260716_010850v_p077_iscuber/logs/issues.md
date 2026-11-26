# Issues

1. Initial symexec failed with `Lack of assertions in some paths for the loop!` at `QCP_examples/CAV/verify_20260716_010850v_p077_iscuber/verify_20260716_010850v_p077_iscuber.c:22`.
   Resolution: added a loop invariant that preserves the absolute-value relation, bounds `i` by `1290`, and records that no scanned nonnegative `k < i` satisfies `k * k * k == abs_a`.

2. `p077_iscuber_proof_manual.v` was empty after symexec because the file already existed.
   Resolution: filled the required manual lemmas `proof_of_p077_iscuber_entail_wit_2_1`, `proof_of_p077_iscuber_entail_wit_2_2`, `proof_of_p077_iscuber_return_wit_1`, `proof_of_p077_iscuber_return_wit_2`, `proof_of_p077_iscuber_return_wit_3`, and `proof_of_p077_iscuber_return_wit_4`.

3. During proof iteration, the return-0 proofs needed an explicit monotonic-cubes argument.
   Resolution: proved the needed order fact via the identity `j^3 - i^3 = (j - i) * (j^2 + ji + i^2)` and nonnegativity of both factors.

References read for this case:
- `QCP_examples/LLM_bench/Engineering/string/search.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`

Final Result: Success
