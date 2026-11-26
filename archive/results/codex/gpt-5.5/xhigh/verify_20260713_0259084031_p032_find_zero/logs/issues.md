# Issues

## Symexec parse failures

- Initial symexec failed on unsupported system angle includes at `verify_20260713_0259084031_p032_find_zero.c:1:9`.
- Resolution: removed the unused system includes and kept the QCP bare verification includes.

## Missing external predicate declaration

- Symexec then failed because `he_pow_spec` was used in the external function contract without an `Extern Coq` declaration.
- First attempted `Z -> Z -> Z -> Assertion`; QCP reported `Cannot unify types fp64 and Z`.
- Resolution: declared `he_pow_spec : fp64 -> fp64 -> fp64 -> Assertion`, matching the `double` arguments and return value.

## Manual proof status

- Current generated `p032_find_zero_goal.v` contains an empty `VC_Correct` module type.
- `p032_find_zero_proof_manual.v` is empty and has no manual witness obligations.
- Dependency-ordered Coq final-check sequence passed.

## References read

- Repo skill: `../skills/verify/SKILL.md`.
- QCP skills and docs requested in the runner prompt under `.agents/skills/`.
- Relevant examples/tutorial for declaration style: `QCP_examples/QCP_demos_LLM/sll_def.h` and `tutorial/T4-2 在规约或断言中使用新定义的分离逻辑谓词.md`.
