# Issues

## Summary

No contract/program mismatch was found. The staged C implementation and the staged
`problem_159_pre` / `problem_159_spec` contract agree:

- If `need > remaining`, the program returns `[number + remaining; 0]`.
- Otherwise, it returns `[number + need; remaining - need]`.

## Encountered Items

- Annotation gate: `qcp-mcp` was not available to the annotation subagent, so the
  annotation phase used the required static quality gate plus main-owned symexec.
  The spec is predicate-first and no C/spec patch was needed.
- Manual VCs: symexec generated five manual obligations:
  `p159_eat_safety_wit_6`, `p159_eat_safety_wit_10`,
  `p159_eat_safety_wit_12`, `p159_eat_return_wit_1`, and
  `p159_eat_return_wit_2`.
- Proof resolution: the three safety VCs were integer range facts from
  `problem_159_pre`; the two return VCs instantiate the two-element result list
  and rebuild `IntArray.full` from the two array cells.
- Proving mode: repository proof scripts were not used because the runner
  boundary restricted this case to the provided QCP commands. The fixed
  `vc-proving-subagent` used serial scratch proving and returned a compiled
  handoff manual. Main integrated only the witness proof bodies.

## Final Checks

- Final symexec reached the end of `p159_eat`.
- Final dependency-ordered `coqc` sequence passed for the staged spec dep,
  goal, proof_auto, proof_manual, and goal_check.
- Formal `p159_eat_proof_manual.v` has no `Admitted.`, no top-level `Axiom`,
  and no helper definitions/lemmas beyond the five required witness lemmas.
- No `common_case_formal_lib` exists for this case; no helper lib update was
  required.
- Active case proving scratch and Coq build side artifacts were cleaned.

Final Result: Success
