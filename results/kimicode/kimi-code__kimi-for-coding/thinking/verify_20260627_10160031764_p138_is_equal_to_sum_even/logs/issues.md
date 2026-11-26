# Issues: p138_is_equal_to_sum_even

## Case
- C file: `QCP_examples/CAV/verify_20260627_10160031764_p138_is_equal_to_sum_even/verify_20260627_10160031764_p138_is_equal_to_sum_even.c`
- Coq dir: `SeparationLogic/examples/CAV/verify_20260627_10160031764_p138_is_equal_to_sum_even/`
- Target function: `p138_is_equal_to_sum_even`

## Summary
No annotation changes were required. The runner-staged C file already contained a correct function contract (`Require INT_MIN <= n && n <= INT_MAX && emp Ensure problem_138_spec(n@pre, __return) && emp`) and the spec in `deps/p138_is_equal_to_sum_even.v` correctly states the mathematical meaning.

Symexec completed successfully and generated three manual return-witness obligations:
- `p138_is_equal_to_sum_even_return_wit_1` (n odd -> returns 0)
- `p138_is_equal_to_sum_even_return_wit_2` (n even but < 8 -> returns 0)
- `p138_is_equal_to_sum_even_return_wit_3` (n even and >= 8 -> returns 1)

## Main proof note
The generated hypotheses use C's remainder operator `%` (Coq `Z.rem`), while the spec uses mathematical `mod` (`Z.mod`). For divisor `2` these coincide exactly, but the proof must bridge them explicitly. The standard library lemma `Z.rem_mod_eq_0` was used in `return_wit_1` and `return_wit_3` to convert between the two. `return_wit_2` was discharged directly by `entailer!` + `lia` because the contradiction came from `n < 8` vs `8 <= n`.

## Final check
- `run_audit.sh` passed with `[audit] SUCCESS`.
- All dependency-ordered `coqc` commands (deps -> goal -> proof_auto -> proof_manual -> goal_check) compiled.
- `p138_is_equal_to_sum_even_proof_manual.v` contains only the three manual witness proofs, with no `Admitted` or extra `Axiom`.
- No `common_case_formal_lib` was needed for this case; the bare spec dependency lives in `deps/`.

Final Result: Success
