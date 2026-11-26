# Issues

- Initial `symexec` failed because the call to `strlen(str)` was missing the caller instantiation `/*@ where l = l, n = len */`.
- The loop invariant was too weak for the generated safety witness, so it was strengthened with `i <= 46340`.
- `p082_prime_length_proof_manual.v` started empty; it was filled with the required manual witness proofs for `safety_wit_4`, `entail_wit_1`, `entail_wit_2`, `return_wit_1`, `return_wit_2`, and `return_wit_3`.
- Final `goal_check` and the required audit script both passed after those fixes.
