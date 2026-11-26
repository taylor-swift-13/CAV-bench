No remaining verification issues.

Checks completed:
- Symexec had already reached the end of `p018_how_many_times` after the final annotation update.
- Dependency-ordered `coqc` passed for `deps/string_bridge.v`, `deps/p018_how_many_times.v`, `p018_how_many_times_goal.v`, `p018_how_many_times_proof_auto.v`, `p018_how_many_times_proof_manual.v`, and `p018_how_many_times_goal_check.v`.
- `p018_how_many_times_proof_manual.v` contains no `Admitted` and no `Axiom`.

Cleanup note:
- Case-local `.tmp` and all visible Coq `.aux` files were removed.
- `logs/.tmp` still shows Codex sandbox mount directories while this agent process is alive; they are device-busy runtime mounts rather than case artifacts.

Final Result: Success
