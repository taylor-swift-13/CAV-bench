No contract_program_mismatch_blocker was encountered.

Notes:
- `symexec` succeeded on the staged annotated C on the first and only run.
- The case-local manual proof was completed in `p118_get_closest_vowel_proof_manual.v`.
- Repo-local compile quirk: compiling the unchanged deps with the exact bare `-Q .../deps ''` command can collide with another case's bare `string_bridge` artifact already present in the wider tree. Final proof checking for this run used a case-local `logs/.tmp/deps_build` overlay containing unchanged copies of this case's deps sources, then compiled `goal`, `proof_auto`, `proof_manual`, and `goal_check` successfully against that overlay.
- Cleanup note: generated `.aux` files and proof scratch files were removed. A tool-managed `logs/.tmp` mount scaffold (`.agents`, `.codex`, `codex-bwrap-synthetic-mount-targets-*`) remained `Device or resource busy` and could not be deleted from inside the session.
