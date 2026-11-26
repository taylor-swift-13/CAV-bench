## Issues

- Symexec initially failed at `QCP_examples/CAV/verify_20260613_0743443408_p135_can_arrange/verify_20260613_0743443408_p135_can_arrange.c:35` with `Error: Lack of assertions in some paths for the loop!`.
- Fix: added a predicate-first loop invariant using staged spec predicate `can_arrange_prefix(i, input_l, max)` together with preserved array ownership and parameter/pre-state equalities.
- After symexec, `p135_can_arrange_proof_manual.v` remained empty while `p135_can_arrange_goal.v` exposed 4 manual obligations: `p135_can_arrange_entail_wit_1`, `p135_can_arrange_entail_wit_2_1`, `p135_can_arrange_entail_wit_2_2`, `p135_can_arrange_return_wit_1`.
- Fix: wrote manual proofs by unfolding `can_arrange_prefix`, `can_arrange_hit`, and `problem_135_spec`, then discharging pure obligations with explicit case splits and `lia`; spatial side stayed a direct `cancel (IntArray.full ...)`.
- Intermediate proof errors during `coqc`:
  - `No such goal` from over-aggressive `repeat split`.
  - missing hypothesis names after `pre_process`.
  - malformed reuse of destructed conjunction hypotheses.
- Fix: rewrote those proofs with explicit nested `split` structure and explicit names instead of relying on fragile generated hypothesis numbering.

## Reference Cases Read

- `QCP_examples/QCP_demos_LLM/sortArray2.c`
- `QCP_examples/QCP_demos_LLM/sortArray3.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`

## Audit

- `bash SeparationLogic/examples/CAV/verify_20260613_0743443408_p135_can_arrange/run_audit.sh` returned `0`.

Final Result: Success
