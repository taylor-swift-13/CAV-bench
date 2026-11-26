# issues

- symexec initially failed with `Lack of assertions in some paths for the loop!` at [verify_20260611_180959v_p044_change_base.c](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260611_180959v_p044_change_base/verify_20260611_180959v_p044_change_base.c:46). Added full `Inv Assert` blocks for the counting loop, zero-fill loop, and write-back loop, plus the required `Extern Coq` declaration for `base_digit_chars`.
- After those annotation fixes, symexec completed and `deps/p044_change_base.v`, `p044_change_base_goal.v`, `p044_change_base_proof_auto.v`, and the empty `p044_change_base_proof_manual.v` all compiled. The remaining failure is only `p044_change_base_goal_check.v`.
- `contract_program_mismatch_blocker`:
  The generated nonzero-branch return VC [p044_change_base_goal.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260611_180959v_p044_change_base/p044_change_base_goal.v:1117) requires proving `p044_change_base_return_wit_1`, where the contract witness `digits : list Z` is universally quantified but the precondition only contains the concrete runtime list `done_digits` coming from the loop invariant and `CharArray.full`.
- Why this is blocked:
  The function contract names its witness `digits`, but the executable C already contains a live local variable `int digits`. Inside QCP-generated body obligations, the local int is renamed to `digits_2`, while the contract witness remains `digits`; there is no way, under the unchanged executable C and unchanged function contract, to express or recover the required equality between the contract witness `digits` and the concrete produced list `done_digits`.
- Why annotation/proof cannot repair it:
  The audit script forbids changing executable C after stripping annotations and forbids changing the function contract text. Renaming the local variable or renaming the contract witness would change one of those forbidden surfaces. Without one of those changes, `p044_change_base_return_wit_1` stays underconstrained and is not a proof-search gap.
- Relevant files:
  [verify_20260611_180959v_p044_change_base.c](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260611_180959v_p044_change_base/verify_20260611_180959v_p044_change_base.c:25)
  [p044_change_base_goal.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260611_180959v_p044_change_base/p044_change_base_goal.v:1117)
  [run_audit.sh](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260611_180959v_p044_change_base/run_audit.sh:1)
- References consulted:
  `QCP_examples/LLM_bench/Engineering/string/memory.c`
  `QCP_examples/QCP_demos_LLM/array_cases.c`
  `SeparationLogic/examples/LLM_bench/Engineering/string/memory_proof_manual.v`

Final Result: Fail
