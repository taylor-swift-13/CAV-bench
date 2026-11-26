# Issues

## Manual VC obligations

- Symptom: `p105_by_length_proof_manual.v` was generated with admitted manual witnesses for `by_length_entail_wit_1..8`, `by_length_entail_wit_9_1..9_11`, `by_length_entail_wit_10`, `by_length_entail_wit_11`, and `by_length_return_wit_1`.
- Resolution: `vc-checking-subagent` classified all manual witnesses as proofable. `vc-proving-subagent` produced a fresh compiled scratch proof; main integrated the helper-free witness proofs into the official manual file.
- Final status: resolved. Official `p105_by_length_proof_manual.v` has no `Admitted`, no `Axiom`, no helper definitions, and no forbidden lemma hits.

## Proving worker recovery

- Symptom: the first `vc-proving-subagent` session produced scratch artifacts but did not return a report after repeated waits and a status request.
- Resolution: main closed the unrecoverable worker session and opened a new fixed `vc-proving-subagent` round. The new round used fresh scratch and treated old scratch only as read-only proof-pattern reference.
- Final status: resolved. Second proving round returned `completed`.

## Cleanup note

- Case `.tmp` proof artifacts and Coq `.aux` files were removed after final compile.
- The sandbox created busy mount directories under `logs/.tmp` during tool execution; file cleanup was attempted, but busy mount points may be runner-owned.

Final Result: Success
