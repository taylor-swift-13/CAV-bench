# Issues

- No verification blocker remains for `p025_factorize`.
- `coqc` on `p025_factorize_proof_manual.v` emitted deprecation warnings for `Nat.mod_divides`, but the proof compiled successfully and no proof obligation was left open.
- Case-local Coq `.aux` files and the case workdir `.tmp` were removed during final cleanup.
- `logs/.tmp` was occupied by the active Codex sandbox runtime during this session and could not be deleted live; it is a runtime mount artifact rather than a proof artifact.
