# Issues

- Initial generated target files were absent in the active Coq case directory. Resolved by adding a checked loop invariant and running the prescribed QCP symexec command.
- Manual proof obligations generated: `p121_solutions_safety_wit_10`, `p121_solutions_entail_wit_1`, `p121_solutions_entail_wit_2_1`, `p121_solutions_entail_wit_2_2`, and `p121_solutions_return_wit_1`.
- `vc-proving` scripted worker fallback: split/prepare succeeded, but worker runner failed before launch with `NameError: name 'use_rocq_mcp' is not defined`; serial fallback in proving scratch completed all witness proofs.
- One main compile rerun issue was a load-path typo in an intermediate command; rerunning with the exact prompt load path passed.
- Cleanup removed case `.tmp` scratch and Coq build side files. `logs/.tmp` still contains busy execution-environment mount/cache directories that are recreated by tool calls and could not be deleted from the active session.

No contract_program_mismatch_blocker was found.
