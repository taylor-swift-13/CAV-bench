## Issues

- Symexec ran exactly once from `QualifiedCProgramming/` and succeeded on `QCP_examples/CAV/proof_20260622_2111459378_p005_intersperse/proof_20260622_2111459378_p005_intersperse.c`.
- The generated Coq files compiled only after binding the case directory itself with an extra load-path entry:
  `-Q examples/CAV/proof_20260622_2111459378_p005_intersperse ''`
  This resolved the generated unqualified `Require Import p005_intersperse.` / case-local module lookups without editing generated files.
- Manual proof obligations completed in `p005_intersperse_proof_manual.v`:
  - `proof_of_p005_intersperse_entail_wit_1`
  - `proof_of_p005_intersperse_entail_wit_2`
  - `proof_of_p005_intersperse_return_wit_1`
- Key proof ingredients:
  - `deps/p005_intersperse.v`: `intersperse_list_sublist_one`, `intersperse_list_sublist_snoc`, `intersperse_list_length`
  - official references:
    - `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
    - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
    - `SeparationLogic/examples/QCP_demos_LLM/int_array_strategy_proof.v`
- Final hand-written proof audit:
  - `p005_intersperse_proof_manual.v`: no `Admitted`, no extra `Axiom`
  - no annotation or staged C changes were made
