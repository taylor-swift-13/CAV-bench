# Issues

## Summary

- Case: `p135_can_arrange`
- Result: verified in the active QCP mirror.
- No `contract_program_mismatch_blocker` was found.

## Work Performed

- Added a predicate-first loop invariant to `QCP_examples/CAV/verify_20260621_15145213640_p135_can_arrange/verify_20260621_15145213640_p135_can_arrange.c`.
- Reused the existing read-only mathematical spec in `deps/p135_can_arrange.v`:
  - `can_arrange_hit`
  - `can_arrange_prefix`
  - `problem_135_pre`
  - `problem_135_spec`
- Proved all four manual witnesses in `p135_can_arrange_proof_manual.v`.

## Issues Encountered

- Initial generated target `.v` files were absent, so the case needed annotation plus symexec before proof work.
- Manual proof obligations were generated for:
  - `p135_can_arrange_entail_wit_1`
  - `p135_can_arrange_entail_wit_2_1`
  - `p135_can_arrange_entail_wit_2_2`
  - `p135_can_arrange_return_wit_1`
- A final-check compile attempt failed once because the final command was mistyped locally as `-R listLib ListLib`; rerunning the exact prompt command with `-R listlib ListLib` succeeded.
- Cleanup removed Coq `.aux`, `.vo`, `.vos`, `.vok`, `.glob` outputs and ordinary scratch files. The active logs `.tmp` directory still contains tool-owned busy sandbox mount roots `.agents` / `.codex` and recreated `codex-bwrap-synthetic-mount-targets-1000` infrastructure while this session is alive; proof/symexec scratch artifacts were removed.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- Required annotation, VC proving, and final-check docs named by the runner prompt.
- Style reference: `QCP_examples/QCP_demos_LLM/majorityElement.c`

Final Result: Success
