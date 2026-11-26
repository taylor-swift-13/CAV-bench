# Issues

- Initial symexec failure on `QCP_examples/CAV/verify_20260705_01214516449_p080_is_happy/verify_20260705_01214516449_p080_is_happy.c:60`:
  - error: `Lack of assertions in some paths for the loop!`
  - fix: added a loop `Inv Assert` carrying the stable string/resource facts plus the logical hidden state `happy_prefix(i, l)` and `happy_adjacent(i, l)`.

- The staged spec in `SeparationLogic/examples/CAV/verify_20260705_01214516449_p080_is_happy/deps/p080_is_happy.v` was kept as-is.
  - `problem_80_spec` is predicate-first and mathematically matches the contract.
  - `happy_prefix` / `happy_adjacent` were sufficient for the loop invariant; no spec rewrite was needed.

- `p080_is_happy_proof_manual.v` was initially empty because symexec preserved the pre-existing empty manual file.
  - added the missing witness proofs:
    - `proof_of_p080_is_happy_entail_wit_1`
    - `proof_of_p080_is_happy_entail_wit_2`
    - `proof_of_p080_is_happy_return_wit_1`
    - `proof_of_p080_is_happy_return_wit_2`
    - `proof_of_p080_is_happy_return_wit_3`
    - `proof_of_p080_is_happy_return_wit_4`
    - `proof_of_p080_is_happy_return_wit_5`

- Ambient compile-path collision while trying the root-level dependency commands exactly as written:
  - symptom: `Required library string_bridge matches several files in path`
  - cause: another CAV case outside the active workspace already exposed a same-name `string_bridge` artifact under the global `examples` loadpath.
  - active-case workaround: verified this case with a narrowed case-local Coq loadpath:
    - bare deps compiled from `.../deps` with `-Q . ''`
    - case files compiled from `SeparationLogic/examples/CAV` with:
      - `-Q verify_20260705_01214516449_p080_is_happy SimpleC.EE.CAV.verify_20260705_01214516449_p080_is_happy`
      - `-Q verify_20260705_01214516449_p080_is_happy/deps ''`
      - `-R ../QCP_demos_LLM SimpleC.EE.QCP_demos_LLM`
      - standard QCP library roots
  - result under the narrowed loadpath: deps, `goal`, `proof_auto`, `proof_manual`, and `goal_check` all compiled successfully.

- Reference examples consulted before editing/proving:
  - `QCP_examples/LLM_bench/Engineering/string/strlen.c`
  - `QCP_examples/LLM_bench/Engineering/string/search.c`
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`
  - `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  - `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v`
  - `SeparationLogic/examples/LLM_bench/Engineering/string/search_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`
