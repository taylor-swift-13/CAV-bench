# Issues

- Initial canonical symexec failed before parsing at line 1 because QCP does not parse unused angle-bracket system includes in the staged C file.
- Resolution: removed the unused system includes from the active QCP annotated C while preserving the function body. The QCP verification headers remain.
- After the include fix, canonical symexec reached the end of `p035_max_element`.
- The generated `p035_max_element_proof_manual.v` is empty, and `VC_Correct` contains no manual obligations.
- Text audit found no `Admitted.`, `Axiom`, `Abort.`, or helper declarations in the manual proof file or staged bare dependency spec.

Reference material read:
- `../skills/verify/SKILL.md`
- QCP official skills under `.agents/skills/`
- QCP annotation docs: annotation guide, pure proposition predicates, array/string guide, spec quality checklist
- QCP group proof docs and final-check guide
- Allowed QCP examples searched for max/array/float patterns

Final Result: Success
