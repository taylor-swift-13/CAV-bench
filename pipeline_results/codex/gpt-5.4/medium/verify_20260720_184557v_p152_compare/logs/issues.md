## Issues

- Symexec initially failed at `QCP_examples/CAV/verify_20260720_184557v_p152_compare/verify_20260720_184557v_p152_compare.c:73` because the `for` loop had no invariant. Fixed by adding an array-prefix invariant in the `array_cases.c` style and an explicit Coq import line for the staged dep module.
- Generated `p152_compare_goal.v` initially could not compile because the staged dep definitions were referenced but not imported. Fixed by adding `/*@ Import Coq Require Import p152_compare */` to the active annotated C and rerunning symexec.
- `goal_check` then exposed the real blocker in `p152_compare_return_wit_1` from `SeparationLogic/examples/CAV/verify_20260720_184557v_p152_compare/p152_compare_goal.v`.

### contract_program_mismatch_blocker

- Failure gate: `p152_compare_return_wit_1`
- Related files:
  - `QCP_examples/CAV/verify_20260720_184557v_p152_compare/verify_20260720_184557v_p152_compare.c`
  - `SeparationLogic/examples/CAV/verify_20260720_184557v_p152_compare/p152_compare_goal.v`
  - `SeparationLogic/examples/CAV/verify_20260720_184557v_p152_compare/deps/p152_compare.v`
- Key generated obligation:
  - After `pre_process`, the return witness universally quantifies `out_l : list Z` and requires proving `p152_compare_result_model game_l guess_l out_l` in the postcondition, while the precondition only contains the concrete computed prefix `out_prefix` in `IntArray.seg data 0 i out_prefix` plus its pointwise `he_abs_spec` property.
- Why this conflicts with the current contract:
  - In the active function contract, `out_l` is introduced in the top-level `With game_l guess_l out_l`, but it appears only in `Ensure`.
  - QCP therefore generates a return VC where `out_l` is an arbitrary logical parameter, not a witness chosen from the computed array contents.
  - The C program computes one specific output array, but the generated VC asks for `p152_compare_result_model game_l guess_l out_l` for an arbitrary `out_l`.
  - This cannot be repaired by annotation strengthening or Rocq proof tactics alone, because the missing fact is not derivable from the program state without changing how the contract quantifies the result list.
- Required upstream fix:
  - Move the result list witness out of the top-level `With` and into an existential postcondition structure that is tied to the returned array contents, or otherwise reformulate the contract so the result-model list is determined by the returned memory state.

- Reference files consulted while fixing the case:
  - `QCP_examples/QCP_demos_LLM/array_cases.c`
  - `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`

Final Result: Fail
