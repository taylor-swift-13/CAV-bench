# Issues

## Symexec failure: missing loop annotation

- Symptom: initial symexec failed at `verify_20260626_14445230514_p076_is_simple_power.c:28:4` with `Lack of assertions in some paths for the loop`.
- Cause: the staged C function had a function contract but no `Inv Assert` for `while (p<=x && count<100)`.
- Fix: added a predicate-first invariant preserving `x/n` pre-state bridges, integer bounds, and `sp_inv(x, n, count, p)`.
- Result: symexec reaches the end of `p076_is_simple_power`.

## Manual proof file initially empty

- Symptom: the failed symexec run created an empty `p076_is_simple_power_proof_manual.v`; later symexec reported `manual proof file not updated` because the file already existed.
- Fix: preserved stale generated files under the case `.tmp` backup, then filled the formal manual file with the six required witness proofs from the proving scratch handoff.
- Manual witnesses proved: `safety_wit_5`, `entail_wit_1`, `entail_wit_2`, `return_wit_1`, `return_wit_2`, `return_wit_3`.

## Final-check command typo

- Symptom: one manual `coqc` attempt failed because the load path was mistyped as `-R compcert.lib`.
- Fix: reran the exact prompt load path with `-R compcert_lib compcert.lib`.
- Result: dependency, goal, proof_auto, proof_manual, and goal_check all compile.

## Tooling note

- `qcp-mcp` was not exposed in this session, so annotation scratch checking used semantic review plus formal symexec as the executable gate.
- `vc-proving` script pipeline was not used because the runner boundary forbids reading or using repo `scripts/`; proving used scratch serial `coqc` fallback.
