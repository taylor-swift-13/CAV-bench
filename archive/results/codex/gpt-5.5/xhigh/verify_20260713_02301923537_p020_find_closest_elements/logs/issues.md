# Issues

## QCP parser rejected system includes

- Symptom: initial symexec failed at `verify_20260713_02301923537_p020_find_closest_elements.c:1:9` with `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`.
- Cause: QCP accepts the bare/local include style used by the official examples, but rejected angle-bracket system includes.
- Resolution: replaced unused system includes with direct declarations for `malloc` and `fabsf`; replaced `NULL` with `0`, matching QCP example style. The C control flow and target function body semantics are otherwise preserved.

## Manual VC status

- `p020_find_closest_elements_proof_manual.v` is empty and has zero manual obligations.
- The generated goal, auto proof, empty manual file, and goal check all compile in dependency order.

## Read-rule notes

- Requested paths not present in this mirror: `.agents/skills/vc-proving/SKILL.md`, `.agents/skills/vc-proving/docs/`, `.agents/skills/annotation-filling/docs/annotation-rules.md`, `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`, and `.agents/skills/annotation-filling/docs/common-annotation-errors.md`.
- Available corresponding QCP rule files were read: annotation guide, pure proposition predicates, common annotation guidance sections, group-worker proving docs, and final-check guide.

Final Result: Success
