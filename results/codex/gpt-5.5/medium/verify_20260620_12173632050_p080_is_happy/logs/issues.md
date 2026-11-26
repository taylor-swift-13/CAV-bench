# Issues

- Annotation r1 generated manual VCs with an `s` versus `s_pre` resource mismatch in `p080_is_happy_entail_wit_4`, `p080_is_happy_return_wit_4`, and `p080_is_happy_return_wit_5`.
  - Resolution: annotation r2 added `s == s@pre` bridge facts to the post-`strlen`, `n < 3`, and `s[0] == s[1]` assertions, then symexec was refreshed.
- Final-check initially failed because refreshed `proof_auto.v` now owned `proof_of_p080_is_happy_return_wit_4` and `proof_of_p080_is_happy_return_wit_5`, while the preserved manual still declared them.
  - Resolution: removed those duplicate manual lemmas; the active manual now contains only the seven non-auto witness proofs.
- Cleanup note: active case `.tmp` and Coq build artifacts were removed. `logs/.tmp/.agents` and `logs/.tmp/.codex` are busy sandbox mounts and could not be removed from inside the runner environment.

Final Result: Success
