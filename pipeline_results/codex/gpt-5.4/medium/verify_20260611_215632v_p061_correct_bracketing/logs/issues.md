# p061_correct_bracketing issues

- Symexec initially failed at the `strlen(brackets)` call because the caller state did not explicitly expose the nonzero-string precondition and `where` instantiation. Fixed by adding:
  - a pre-call `Assert` with `forall k, Znth(k,l,0) != 0`
  - `/*@ where l = l, n = Zlength(l) */`
- Symexec then failed on the `for` loop due to missing loop invariant. Fixed by adding a predicate-first invariant:
  - `level == bracket_balance(sublist(0, i, l))`
  - processed-prefix nonnegativity
  - `level <= i`, `n < INT_MAX`
- Generated manual obligations for loop-step entailments were then discharged in [p061_correct_bracketing_proof_manual.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260611_215632v_p061_correct_bracketing/p061_correct_bracketing_proof_manual.v).
- Current blocker is in the remaining return witnesses. After the latest symexec refresh, only these are missing:
  - `proof_of_p061_correct_bracketing_return_wit_1`
  - `proof_of_p061_correct_bracketing_return_wit_2`
  - `proof_of_p061_correct_bracketing_return_wit_3`
- Blocker evidence:
  - `p061_correct_bracketing_return_wit_1` quantifies both contract-level `n` and local `n_2`, but the antecedent only constrains `n_2 = Zlength(l)`.
  - The consequent still requires `CharArray.full brackets_pre (n + 1) ...`.
  - There is no antecedent fact relating contract-level `n` to `n_2` or `Zlength(l)`, so the return witness shape is underconstrained at the annotation/generator boundary.
  - This is visible in [p061_correct_bracketing_goal.v](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/SeparationLogic/examples/CAV/verify_20260611_215632v_p061_correct_bracketing/p061_correct_bracketing_goal.v) around `p061_correct_bracketing_return_wit_1` / `_2` / `_3`.
- This is not a confirmed `contract_program_mismatch_blocker`: the intended contract semantics still match the implementation idea. The blocker is that the audit-fixed contract/executable naming shape leaves generated return witnesses without the linking fact needed for final contract reconstruction.
- Reference material actually consulted:
  - `tutorial/T8-function-call.md`
  - `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/kmp_rel_proof_manual.v`
  - `.agents/skills/annotation-filling/docs/reference-cases.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/verify_20260611_215632v_p061_correct_bracketing/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/verify_20260611_215632v_p061_correct_bracketing/logs/agent_last_message_20260611_220103.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
