# Issues

## QCP parser compatibility

- Initial symexec failed on unsupported angle-bracket standard includes at `verify_20260713_02480721823_p030_get_positive.c:1`.
- Resolution: removed unused system includes and kept the QCP verification headers.

## QCP C subset compatibility

- Symexec then failed on `(size_t)` in the malloc size expression, undeclared `NULL`, and post-increment inside an array subscript.
- Resolution: rewrote these to QCP-compatible equivalent forms: removed the `size_t` cast, used `0` for null, and split `out.data[out.size++] = ...` into a write followed by `out.size++`.

## Allocation declaration

- Symexec reported `malloc` as undeclared after system includes were removed.
- Resolution: added a local QCP declaration for `malloc` with a minimal `emp` spec, sufficient for the current generated VC set.

## Manual proof status

- `p030_get_positive_proof_manual.v` is empty.
- `p030_get_positive_goal.v` declares an empty `VC_Correct` module type, so there are no manual witness obligations.

## References read

- Repo-level CAV verify skill: `../skills/verify/SKILL.md`.
- QCP skills and docs requested in the prompt under `.agents/skills/`.
- Official QCP examples consulted for syntax/allocation style: `QCP_examples/QCP_demos_LLM/kmp_rel.c`, `QCP_examples/QCP_demos_LLM/array_auto.c`, and `QCP_examples/QCP_demos_LLM/2DIntArray.c`.
