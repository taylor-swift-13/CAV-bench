# Issues

## Resolved

- Initial symexec failed before C analysis because QCP rejected angle-bracket system includes:
  `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT` at line 1.
  Fixed by removing only the standard-library include lines from the active QCP C mirror and keeping the function body unchanged with QCP bare verification headers.
- The requested QCP files `.agents/skills/vc-proving/SKILL.md`, `.agents/skills/vc-proving/docs/`, and annotation docs `annotation-rules.md`, `predicate-first-annotation.md`, and `common-annotation-errors.md` were absent in this mirror. Used the present official replacements: annotation guide docs, vc-checking docs, group-worker proving docs, final-check docs, and forbidden lemma list.

## Proof status

- Symexec reaches the end of `p004_mean_absolute_deviation`.
- Generated `p004_mean_absolute_deviation_proof_manual.v` is empty; there are no manual obligations.
- Dependency-ordered Coq final-check sequence passed for dep, goal, proof_auto, proof_manual, and goal_check.
- Structural scan found no `Admitted.`, extra `Axiom`, or forbidden lemma use in the manual proof/target files.

Final Result: Success
