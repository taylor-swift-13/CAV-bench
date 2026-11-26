# Issues

- `contract_program_mismatch_blocker`
  - Failure gate: `p030_get_positive_return_wit_1` in [p030_get_positive_goal.v](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260716_150823v_p030_get_positive/p030_get_positive_goal.v:368)
  - Active proof attempt: [p030_get_positive_proof_manual.v](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260716_150823v_p030_get_positive/p030_get_positive_proof_manual.v:129)
  - Relevant C path: [verify_20260716_150823v_p030_get_positive.c](/home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP_examples/CAV/verify_20260716_150823v_p030_get_positive/verify_20260716_150823v_p030_get_positive.c:39)
  - Symptom: the postcondition branch for successful allocation requires `IntArray::full(*out_data, __return, out)`, but the program allocates `l_size * sizeof(int)` bytes once, stores only the positive prefix, and returns the original base pointer.
  - Concrete mismatch:
    - Program resource after the loop is `IntArray.seg(data, 0, out_size, out) * IntArray.undef_seg(data, out_size, l_size)`.
    - Contract requires only the shorter returned array resource of length `out_size`.
    - When any non-positive element exists, `out_size < l_size`, so the residual `IntArray.undef_seg(data, out_size, l_size)` is real leftover ownership and cannot be discharged by annotation or proof.
  - Why this is not repairable in Verify:
    - Strengthening or weakening loop annotations does not remove the leftover allocated suffix.
    - Manual proof cannot legally discard owned memory.
    - Changing the contract is forbidden.
    - Changing the implementation to allocate exactly `out_size` would alter original program semantics/behavior and is outside Verify scope.
  - Minimal successful steps completed before blocker:
    - Added missing `malloc` import/spec and a loop invariant so `symexec` reaches file end.
    - Re-ran `symexec` with local dep import `p030_get_positive`.
    - Recompiled `deps -> goal -> proof_auto`.
  - References consulted inside allowed scope:
    - `QCP_examples/Applications_human/cnf_trans/cnf_trans.c`
    - `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`
    - `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

Final Result: Fail
