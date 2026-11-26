# Issues

## Issue 1: Return witness proofs needed for proof_manual.v
- **Phenomenon**: proof_manual.v had 3 Admitted return_wit lemmas after symexec generation.
- **Root cause**: symexec generates only proof stubs; manual proof required.
- **Resolution**: Wrote complete proofs using separation logic tactics (pureIntros, _derivable1_andp_intros, derivable1s_coq_prop_r) and Coq arithmetic lemmas.

## Issue 2: Relating Z.rem and Z.modulo for divisor 2
- **Phenomenon**: The C program uses `n % 2` (Z.rem) while the spec uses `n mod 2` (Z.modulo). These differ for negative odd numbers.
- **Root cause**: No built-in lemma directly relates Z.rem and Z.modulo equality-to-zero for divisor 2.
- **Resolution**: Proved `rem_mod_equiv_2` lemma using `Z.quot_rem` + `Z.quot_mul` for the forward direction and `Z.mod_divide` + `Z.quot_rem` + `Z.quot_mul` for the reverse direction. Key insight: both are zero exactly when n is divisible by 2.

## Issue 3: entailer_pure tactic failure
- **Phenomenon**: The `entailer_pure` tactic failed with "Cannot find witness" on the post-pureIntros goal `emp |-- coq_prop P && emp`.
- **Root cause**: The `andp_cancel` tactic's internal `andp_lift` couldn't handle the LHS being just `emp` while RHS has `coq_prop P && emp`.
- **Resolution**: Used manual decomposition with `_derivable1_andp_intros` to split into two subgoals: `emp |-- coq_prop P` (solved via `derivable1s_coq_prop_r`) and `emp |-- emp` (solved via `derivable1_refl`).
