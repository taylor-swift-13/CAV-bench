# Issues

## Resolved

- Initial symexec failed at `verify_20260701_04290013867_p154_cycpattern_check.c:67` with `Lack of assertions in some paths for the loop`.
  Added predicate-first loop invariants for `rotation_match_at`, `rotation_occurs_at_shift`, and `p154_cycpattern_check`, using the existing staged predicates from `deps/p154_cycpattern_check.v`.

- After adding invariants, symexec failed at `verify_20260701_04290013867_p154_cycpattern_check.c:138` with `Fail to Remove Memory Permission of idx`.
  The post-body assertion dropped block-local variable ownership. Fixed by retaining `idx` facts in the loop-body assertion, and retaining analogous `ok` facts in caller loop assertions.

- `goal_check.v` initially failed because `p154_cycpattern_check_proof_manual.v` was an existing empty file, so symexec did not regenerate the manual proof skeleton.
  Preserved the empty file under active Coq `.tmp/`, regenerated the manual skeleton, then proved all manual witnesses.

- Final spec bridge obligations needed reusable mathematical facts connecting `rotation_any_search` / `rotation_shift_has_match` over `list Z` to `problem_154_spec` over strings/ascii.
  Integrated proved helper lemmas into active `p154_cycpattern_check_lib.v`; the final manual file imports that active helper lib and contains only `proof_of_*` witness lemmas.

- One final-check compile attempt used a mistyped load path (`-R compcert.lib` instead of `-R compcert_lib compcert.lib`).
  Reran the exact QCP load path; the proof compiled successfully.

## References Read

- Repo skill: `../skills/verify/SKILL.md`.
- QCP skills and docs requested in the prompt, including annotation, VC, and final-check docs.
- Style/examples consulted: `QCP_examples/QCP_demos_LLM/sll_auto.c`, `QCP_examples/QCP_demos_LLM/simple_arith/Always_pos.c`, `SeparationLogic/examples/QCP_demos_LLM/kmp_lib.v`, `SeparationLogic/examples/QCP_demos_LLM/kmp_rel_proof_manual.v`.

No `contract_program_mismatch_blocker` was found.

Final Result: Success
