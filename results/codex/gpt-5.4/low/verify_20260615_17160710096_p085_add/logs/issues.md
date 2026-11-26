Case: `p085_add`

Issue 1:
Initial `symexec` failed with `Lack of assertions in some paths for the loop` at the `for` loop.
Resolution: added a loop invariant that keeps `lst/lst_size` fixed, preserves `0 <= lst_size < INT_MAX`, `lst_size == Zlength(lv)`, carries `add_int_range(lv)`, and states `s == sum_even_at_odd_upto(i, lv)`.

Issue 2:
After VC generation, `goal_check` failed because `proof_manual.v` was empty.
Resolution: proved the remaining manual witnesses:
`proof_of_p085_add_safety_wit_14`,
`proof_of_p085_add_entail_wit_1`,
`proof_of_p085_add_entail_wit_2_1`,
`proof_of_p085_add_entail_wit_2_2`,
`proof_of_p085_add_return_wit_1`.

Reference cases read:
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `.agents/skills/annotation-filling/docs/reference-cases.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`

Audit result:
`bash SeparationLogic/examples/CAV/verify_20260615_17160710096_p085_add/run_audit.sh` returned `0`.

Final Result: Success
