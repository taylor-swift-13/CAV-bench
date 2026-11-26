No unresolved verification issues remain for `p127_intersection`.

- Annotation fix: added the loop invariant needed for the primality-check loop in `verify_20260710_02233316214_p127_intersection.c`.
- Proof status: all required manual witnesses in `p127_intersection_proof_manual.v` are proved and `p127_intersection_goal_check.v` compiles.
- Cleanup note: the case-local Coq `.tmp/` scratch tree and generated `.aux` files were removed. `logs/.tmp` is a Codex runtime mount directory owned by the execution environment and could not be removed from inside the sandbox.
