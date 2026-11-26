# Issues Log: p047_median

## Summary
No verification issues encountered. The staged `verify_20260713_13300132577_p047_median.c`
contains no function-level `Require`/`Ensure` contract and no loop invariants/assertions that
generate manual proof obligations. The QCP mirror was accepted by the runner-provided audit
sequence as-is.

## Steps Performed
1. Confirmed Coq version `8.20.1`.
2. Ran `linux-binary/symexec` on the staged annotated C file successfully.
3. Compiled the dependency-ordered Coq sequence:
   - `deps/p047_median.v`
   - `p047_median_goal.v`
   - `p047_median_proof_auto.v`
   - `p047_median_proof_manual.v`
   - `p047_median_goal_check.v`
4. Ran the workspace `run_audit.sh`; it reported `[audit] SUCCESS`.

## Notes
- The listed QCP official skill files under `QualifiedCProgramming/.agents/skills/` were not
  present in the current mirror, so verification proceeded using the repo-level
  `../skills/verify/SKILL.md` and the runner prompt commands.
- No annotation changes were required because the source integrity check expects the original
  executable C and an empty contract set, and `proof_manual.v` has no manual obligations.

Final Result: Success
