## contract_program_mismatch_blocker

- Failure gate: `p127_intersection_safety_wit_21` generated from the loop guard `i * i <= l`.
- Relevant files:
  - `QCP_examples/CAV/verify_20260615_23302618099_p127_intersection/verify_20260615_23302618099_p127_intersection.c`
  - `SeparationLogic/examples/CAV/verify_20260615_23302618099_p127_intersection/p127_intersection_goal.v`
- Symexec issue fixed before blocker:
  - Added loop invariant and local-variable resources so symexec no longer fails with `Lack of assertions in some paths for the loop` or `Fail to Remove Memory Permission`.
- Blocker evidence:
  - After symexec, `p127_intersection_safety_wit_21` requires proving `i * i <= INT_MAX` from only:
    - `2 <= i`
    - `l >= 2`
    - `prime_prefix i l`
  - The generated VC does not carry any stronger bound that keeps `i * i` inside signed-`int` range for all allowed inputs.
- Why this is a contract/program mismatch:
  - The current contract allows endpoints in `[-1000000000, 1000000000]`.
  - Example allowed by the contract:
    - `interval1 = [-1000000000, 1000000000]`
    - `interval2 = [-1000000000, 1000000000]`
  - Then `l = inter_len = 2000000000`.
  - In the loop, `i` can reach `46341`, and `46341 * 46341 = 2147488281 > INT_MAX`.
  - So the C expression `i * i` in the loop condition can overflow signed `int`, which is UB in C.
- Why annotation/proof cannot repair it:
  - QCP is correctly asking for a safety proof of the actual C expression.
  - The only ways to discharge this VC are:
    - strengthen the function contract/input range so `l` is small enough, or
    - change the implementation to avoid overflow, e.g. `i <= l / i` or wider arithmetic.
  - Both are outside permitted verify-only repair for this case.
- Audit status:
  - `bash SeparationLogic/examples/CAV/verify_20260615_23302618099_p127_intersection/run_audit.sh` remains nonzero.
  - Direct `coqc` failure on `p127_intersection_goal_check.v` is downstream of missing manual proofs caused by the safety blocker above.
- References read and used:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `.agents/skills/annotation-filling/docs/qcp-resource-reclaim-errors.md`

Final Result: Fail
