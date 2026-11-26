# Issues

- Initial symexec failed with `Lack of assertions in some paths for the loop` at the nested loops.
  - Fix: added predicate-first loop invariants using `scanned_i`, `scanned_j`, and `scanned_k`, preserving `IntArray::full` and the pre-state bridges.
- After adding loop invariants, symexec reported missing live local variable permissions for `j`/`k`.
  - Fix: preserved unused function-scope locals with `has_permission(&j)` / `has_permission(&k)` in surrounding loop assertions.
- `goal_check.v` initially failed because generated `proof_auto.v` did not provide `safety_wit_6`, `safety_wit_7`, `entail_wit_1..6`, or `return_wit_1..2`.
  - Fix: added real manual witness proofs in `p040_triples_sum_to_zero_proof_manual.v`.
  - The false-return proof uses `IntArray.full_Zlength` plus a six-way ordering split to connect the ordered scan predicate to the unordered spec.
- Subagent spawn was attempted for `annotation-subagent`, but the multi-agent spawn facility failed before creating a worker. Work continued with scratch-first/main-owned integration discipline.
- Cleanup note: all `.aux` files were removed. `logs/.tmp` is a sandbox-created busy mount placeholder and could not be removed from inside the running process.

References used: `.agents/skills/*` required docs, `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`, and array/proof docs named in the prompt.
