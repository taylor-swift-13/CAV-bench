# Issues

## Parser-facing includes

- Symptom: initial canonical symexec failed at `verify_20260713_03065716901_p045_triangle_area.c:1:9` with `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`.
- Cause: the QCP parser for this workflow rejects unused standard angle-bracket includes in the staged source.
- Resolution: removed unused standard library includes while preserving the function signature and body. Kept QCP quoted headers.

## Manual obligations

- Symexec reached the end of `p045_triangle_area`.
- Generated `p045_triangle_area_proof_manual.v` is empty and contains no manual obligations.
- No `Admitted.`, `Axiom`, forbidden lemma, or manual helper declaration was found in the final manual proof file.

## References read

- Repo skill: `../skills/verify/SKILL.md`
- QCP skills: `verification-orchestrator`, `annotation-filling`, `annotation-checking`, `vc-checking`, `group-worker-proving`, `final-check`
- QCP docs: spec quality checklist, annotation guide, pure proposition predicates, array/string guide, group-worker proof docs, final-check guide, orchestrator phase/forbidden-lemma docs
- Allowed examples searched for float/triangle support; no float example was found in the allowed reference set.

Final Result: Success
