# Issues

## qcp-mcp unavailable in annotation phase

- Phase: annotation
- Symptom: `annotation-subagent` did not have `qcp-mcp` tooling available.
- Resolution: used static annotation fallback and then validated the candidate with the official `linux-binary/symexec` command. Symexec reached the end of `p051_remove_vowels` successfully.

## Manual VC obligations

- Phase: vc-proving
- Symptom: generated `p051_remove_vowels_proof_manual.v` contained 14 admitted manual witnesses.
- Resolution: `vc-checking-subagent` classified all witnesses as proofable; `vc-proving-subagent` completed a serial `coqc` fallback proof in scratch. Main integrated the helper-free compiled handoff manual. No helper lemmas or new imports were required.

## Local Coq load-path collision

- Phase: final-check
- Symptom: the prompt's bare dependency command without `-exclude-dir deps` failed locally because `Require Import string_bridge` matched the active case `deps/string_bridge.vo` and an unrelated pre-existing CAV workspace `deps/string_bridge.vo` outside the allowed write scope.
- Resolution: final dependency-ordered Coq checks were run with the active case deps still bound by `-Q examples/CAV/verify_20260625_2354092384_p051_remove_vowels/deps ''`, and with `-exclude-dir deps` added to the recursive `-R examples SimpleC.EE` path to avoid unrelated bare deps. All active case deps, goal, proof_auto, proof_manual, and goal_check compiled.

## Cleanup note

- Active proof scratch `.tmp` and Coq `.aux` files were removed.
- `logs/.tmp` contains sandbox-owned busy mount entries (`.agents` / `.codex`) that could not be deleted from inside the running process and are not proof artifacts.
