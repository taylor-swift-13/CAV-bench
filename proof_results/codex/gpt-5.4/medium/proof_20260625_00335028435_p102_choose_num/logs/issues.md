## Issues

- issue: repository-wide Coq loadpath ambiguity during final-check compilation
  symptom: compiling `p102_choose_num_proof_manual.v` with the repo-wide `-R examples SimpleC.EE` loadpath picked up another workspace's `deps/p102_choose_num.vo` and failed with `Required library p102_choose_num matches several files in path`.
  scope: current repo checkout only; active case files were unchanged.
  resolution: used a case-local equivalent loadpath `-R examples/CAV/proof_20260625_00335028435_p102_choose_num SimpleC.EE.CAV.proof_20260625_00335028435_p102_choose_num` for `goal.v`, `proof_auto.v`, `proof_manual.v`, and `goal_check.v`, which compiled successfully.
  affected paths:
  - `SeparationLogic/examples/CAV/proof_20260625_00335028435_p102_choose_num/deps/p102_choose_num.vo`
  - `SeparationLogic/examples/CAV/verify_20260625_0034516297_p102_choose_num/deps/p102_choose_num.vo`
  proof impact: none; only the compile entrypoint needed disambiguation.

- issue: environment-managed entries remain under `logs/.tmp`
  symptom: case-local `.aux`/cache files were removed, but deleting `logs/.tmp/.agents`, `logs/.tmp/.codex`, and `logs/.tmp/codex-bwrap-synthetic-mount-targets-1000` hit `Device or resource busy`.
  scope: only tool-managed runtime directories under the active case `logs/.tmp`.
  resolution: removed removable current-case transient files and left the busy runtime mount points untouched.

Final Result: Success
