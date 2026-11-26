# Issues

- Existing annotation lacked a loop invariant for `p072_will_it_fly`; symexec/proof would not have enough facts to connect the loop to `problem_72_spec`.
  - Fix: added a predicate-first `Inv Assert` tracking prefix sum, processed mirror equality, index bounds, input preservation, and `IntArray::full`.
- Manual proof obligations required bridges from the loop invariant to the staged spec.
  - Fix: proved all six generated manual witnesses in `p072_will_it_fly_proof_manual.v`.
  - Main proof facts used: `sublist_split`, `sublist_single`, `sum_app`, `sublist_self`, `list_eq_ext`, `rev_nth`, and local induction over `fold_left`.
- Cleanup note: case `.tmp` and Coq `.aux` files were removed. Two execution-sandbox mount directories under `logs/.tmp` remained busy during cleanup: `.agents` and `.codex`.

References read:
- `../skills/verify/SKILL.md`
- QCP skills under `.agents/skills/`
- QCP examples: `QCP_examples/QCP_demos_LLM/sum.c`, `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

Final Result: Success
