# Issues

## Manual return witness

- Symptom: `p060_sum_to_n_proof_manual.v` contained generated diagnostic `proof_of_sum_to_n_return_wit_1_split_goal_1` ending in `Abort` and the real witness `proof_of_sum_to_n_return_wit_1` ending in `Admitted`.
- Location: `SeparationLogic/examples/CAV/verify_20260714_1833085302_p060_sum_to_n/p060_sum_to_n_proof_manual.v`.
- Resolution: removed the diagnostic split-goal block and proved `proof_of_sum_to_n_return_wit_1` directly. The proof unfolds the imported nat-based spec adapter, proves `n * (n + 1)` is even, rewrites the generated C division as `Z.quot`, and closes the `Z.to_nat` equality via `Nat2Z.inj`.

## Reference and audit notes

- Used QCP official skill docs from `.agents/skills/` and relevant proof examples from `QCP_demos_LLM`.
- Accidental broad search output included paths outside the intended reference set, including `QCP_demos_human` and low-level `SeparationLogic` library paths. Those results were not used as acceptance evidence or proof source; the final proof relies only on the active case files, staged spec dependency, official QCP docs, and allowed LLM demo proof style.
- No `contract_program_mismatch_blocker` found. The implementation returns `n * (n + 1) / 2`, matching the staged spec `2 * output = n * (n + 1)` under `1 <= n <= 46340`.
