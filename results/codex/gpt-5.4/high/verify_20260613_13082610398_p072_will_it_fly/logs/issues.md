# Issues

## Resolved

- `symexec` initially failed with `Lack of assertions in some paths for the loop!` at the `for` loop in `p072_will_it_fly`.
  - Fix: added one `Inv Assert` for the loop and three branch/return `Assert`s in `QCP_examples/CAV/verify_20260613_13082610398_p072_will_it_fly/verify_20260613_13082610398_p072_will_it_fly.c`.
- After annotation fix, `goal_check` first failed on missing `proof_of_p072_will_it_fly_safety_wit_7`.
  - Fix: added a manual proof in `SeparationLogic/examples/CAV/verify_20260613_13082610398_p072_will_it_fly/p072_will_it_fly_proof_manual.v` using `will_it_fly_int_range`, `sublist_split`, `sublist_single`, and `sum_app`.
- `goal_check` then exposed seven more missing manual witnesses:
  - `entail_wit_1`, `entail_wit_3`, `entail_wit_4`, `entail_wit_5`
  - `return_wit_1`, `return_wit_2`, `return_wit_3`
  - Fix: proved all seven manually in the same `p072_will_it_fly_proof_manual.v`.
- Final proving blocker was a proof-engineering issue in `return_wit_3` around rewriting `rev`/index arithmetic.
  - Fix: switched to a direct contradiction path `apply mismatch; rewrite Hpal at 1; unfold Znth; rewrite rev_nth; ...`.

## References Read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `.agents/skills/annotation-filling/docs/reference-cases.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`

## Notes

- No contract change.
- No executable C change after stripping QCP annotations/comments.
- No `common_case_formal_lib` existed for this case, and none was added.
- Required audit script `SeparationLogic/examples/CAV/verify_20260613_13082610398_p072_will_it_fly/run_audit.sh` returned `0`.

Final Result: Success
