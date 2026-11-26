## Issues

- Initial audit failed at symexec with `Lack of assertions in some paths for the loop` in `verify_20260615_17004928406_p076_is_simple_power.c`.
- Fix: added a loop `Inv Assert` capturing the predicate-first loop state:
  `sp_inv(x, n, count, p)`, bounds for `count` and `p`, and preserved pre-state facts for `x` and `n`.
- After symexec succeeded, `goal_check` failed because `proof_auto.v` did not provide:
  `proof_of_p076_is_simple_power_safety_wit_5`,
  `proof_of_p076_is_simple_power_entail_wit_1`,
  `proof_of_p076_is_simple_power_entail_wit_2`,
  `proof_of_p076_is_simple_power_return_wit_1`,
  `proof_of_p076_is_simple_power_return_wit_2`,
  `proof_of_p076_is_simple_power_return_wit_3`.
- Fix: filled those manual witnesses in `p076_is_simple_power_proof_manual.v` using pure arithmetic and `sp_inv`.

## References Used

- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`

Final Result: Success
