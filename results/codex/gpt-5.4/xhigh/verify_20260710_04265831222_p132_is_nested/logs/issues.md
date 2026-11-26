# Issues

- No `contract_program_mismatch_blocker` was found.
- `p132_is_nested` passed symexec refresh and the full dependency-ordered QCP final-check compile sequence.
- Runtime-managed mount points `logs/.tmp/.agents` and `logs/.tmp/.codex` were busy during cleanup and were not removed. They are environment artifacts, not case proof artifacts.
