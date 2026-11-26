## Issues

- Symexec first failed at `QCP_examples/CAV/verify_20260706_222909v_p049_modp/verify_20260706_222909v_p049_modp.c:15` with `Lack of assertions in some paths for the loop!`.
  Resolution: added a loop invariant capturing `0 <= i <= n`, preserved parameter facts, `0 <= out < p`, and `out == pow2_mod(i, p)`.

- First proving attempt showed `p049_modp_entail_wit_2` was semantically blocked because the loop invariant did not preserve the bound `p <= INT_MAX`.
  Resolution: strengthened the invariant with `0 <= n && n <= INT_MAX` and `1 < p && p <= INT_MAX`, reran symexec, then rebuilt `goal.v` and `proof_auto.v`.

- Manual proof mismatch after the second symexec came from using the stale compiled `p049_modp_goal.vo`.
  Resolution: recompiled `p049_modp_goal.v` and `p049_modp_proof_auto.v` before finishing `p049_modp_proof_manual.v`.

- The final manual proof for `p049_modp_entail_wit_2` required treating C `%` as `Z.rem`, not `Z.modulo`.
  Resolution: used `Z.rem_bound_pos`, `Z.rem_mod_nonneg`, `Int_signed_eq`, `Z.mul_mod_idemp_l`, and `Z.pow_succ_r`.

- Final checks:
  - symexec succeeded on the active annotated C
  - deps / goal / proof_auto / proof_manual / goal_check all compiled
  - `p049_modp_proof_manual.v` has no `Admitted` and no forbidden lemma hits
  - case-local `.aux` and `.tmp` artifacts were removed

Final Result: Success
