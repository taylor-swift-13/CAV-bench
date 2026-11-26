# Issues

## Annotation

- Initial formal C had no loop invariants for `p108_count_nums`.
- Resolution: added predicate-first invariants using existing spec predicates:
  - `count_nums_prefix(i, input_l, num)` for the processed outer prefix.
  - `digit_scan_state(Zabs(input_l[i]), w, sum)` for the inner digit loop.
- `annotation-subagent` scratch symexec initially hit include-path and pure `n[i]` inference issues; the accepted patch uses logical `input_l[i]` in pure assertions.
- No `common_case_formal_lib` / dep update was needed.

## Proof

- Generated manual obligations: 12 witness lemmas in `p108_count_nums_proof_manual.v`.
- `vc-checking-subagent` classified all as proofable or needs local mathematical reasoning; no annotation-bug was found.
- `vc-proving-subagent` proved the witnesses in scratch and returned a helper-free handoff manual.
- Main integrated only witness proof bodies into the formal manual.

## Final Check

- Final symexec succeeded and left the manual proof file intact.
- Dependency-ordered Coq compile succeeded after one retry:
  - The first `goal_check` attempt failed because I mistyped `-R listlib ListLib` as `-R listLib ListLib`.
  - Rerunning the exact prescribed `goal_check` command passed.
- Review found no `Admitted.`, `admit`, `Axiom`, or `Parameter` in `p108_count_nums_proof_manual.v` or `deps/p108_count_nums.v`.
- `p108_count_nums_proof_manual.v` contains only the generated witness proof lemmas and no helper definitions.

## References Read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/{sum_proof_manual.v,array_cases_proof_manual.v,majorityElement_proof_manual.v}` was located as proof-style context; no proof text was copied.
