# Issues

## Resolved

- Initial official symexec failed at function exit with `Fail to Remove Memory Permission of i`.
  - Cause: final full `Assert` blocks omitted the live local slot for `int i`.
  - Fix: added `undef_data_at(&i)` to the two final assertions around `out->size = output_size;`.

- Failed symexec left zero-byte target `.v` files and prevented `proof_manual.v` skeleton generation.
  - Fix: backed up stale target files under case `.tmp`, reran symexec after annotation repair, then used the valid scratch manual skeleton generated during annotation validation.

- Manual proof obligations were missing from formal `proof_manual.v`.
  - Missing witnesses: `safety_wit_10`, `safety_wit_11`, `entail_wit_1`, `entail_wit_2`, `entail_wit_3_1`, `entail_wit_3_2`, `entail_wit_4_1` through `entail_wit_4_5`, `entail_wit_5_1`, `entail_wit_5_2`, `return_wit_1`.
  - Fix: proved all manual witnesses in scratch, then integrated the helper-free witness-only manual into the formal file.

## Proof Notes

- Hardest obligations were `entail_wit_4_2` and `entail_wit_4_3`, which require trial-division reasoning to prove that `i` is prime before appending it.
- The final manual keeps all helper reasoning inside local `assert` blocks; no top-level helper lemma, definition, axiom, or admitted proof was added.

## References Read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_auto.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/QCP_demos_LLM/int_array_merge_rel.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/int_array_merge_rel_proof_manual.v`

No contract_program_mismatch_blocker found.
