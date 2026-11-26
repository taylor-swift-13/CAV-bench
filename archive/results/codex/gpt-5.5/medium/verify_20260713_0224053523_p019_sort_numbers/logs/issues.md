# Issues

## QCP parser rejected system includes

- Symptom: the first canonical symexec run failed at `verify_20260713_0224053523_p019_sort_numbers.c:1:9` with `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`.
- Cause: this QCP parser accepts quoted QCP include directives, but the staged file began with unused angle-bracket system includes.
- Resolution: removed the unused system includes from the active QCP mirror and declared the needed `CharArray::full` external predicate directly. The function contract itself was unchanged.

## Requested read-only docs missing in this checkout

- `.agents/skills/vc-proving/SKILL.md` was not present; the checkout provides `vc-proving/scripts/` and the proof guidance under `.agents/skills/group-worker-proving/docs/`.
- `.agents/skills/annotation-filling/docs/annotation-rules.md`, `predicate-first-annotation.md`, and `common-annotation-errors.md` were not present; the available replacement guidance was read from `annotation-guide.md`, `array-string-guide.md`, `branch-control-annotation.md`, `pure-proposition-predicates.md`, and `qcp-reference-guide.md`.

## Manual proof obligations

- `p019_sort_numbers_proof_manual.v` is empty after symexec, so there are no manual witness obligations for this declaration-only case.
- Final structural scans found no `Admitted.`, `Axiom`, `Abort.`, or forbidden proof lemma usage.

Final Result: Success
