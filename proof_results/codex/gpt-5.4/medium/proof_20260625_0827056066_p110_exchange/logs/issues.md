# Issues

- Scope: `run-proof` only on `p110_exchange`; no edits to the staged C, contracts, loop invariants, assertions, or generated `.v` files other than `p110_exchange_proof_manual.v`.
- Symexec: ran exactly once from `QualifiedCProgramming/`; generation succeeded for `p110_exchange_goal.v`, `p110_exchange_proof_auto.v`, `p110_exchange_proof_manual.v`, and `p110_exchange_goal_check.v`.
- Proof work:
  - `proof_of_p110_exchange_entail_wit_2_1` / `2_2` and `5_1` / `5_2` needed explicit `count_even_upto` unfolding plus `sublist_split` / `sublist_single` rewrites to connect loop-step updates with `count_even_list`.
  - `proof_of_p110_exchange_entail_wit_3` and `4` needed exit-state normalization for `i = lst1_size_pre` and `count_even_upto 0`.
  - `proof_of_p110_exchange_return_wit_1` and `2` needed the arithmetic link from total even counts to `problem_110_spec`, after normalizing `count_even_upto` at full length.
- Reference examples consulted:
  - `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/eval_proof_manual.v`
- Final-check audit:
  - `p110_exchange_proof_manual.v` compiles and contains no `Admitted`.
  - `p110_exchange_goal_check.v` compiles.
  - The only remaining `Admitted` / `Axiom` hits are the expected generated ones in `p110_exchange_proof_auto.v` and `p110_exchange_goal.v`.
  - Case-local `.aux` files were removed after compilation.

Final Result: Success
