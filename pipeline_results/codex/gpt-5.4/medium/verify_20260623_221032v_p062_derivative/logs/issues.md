## Issues

- gate: annotation/symexec
- status: contract_program_mismatch_blocker
- target: `QCP_examples/CAV/verify_20260623_221032v_p062_derivative/verify_20260623_221032v_p062_derivative.c`
- deps: `SeparationLogic/examples/CAV/verify_20260623_221032v_p062_derivative/deps/p062_derivative.v`

### Symptoms

- Initial `symexec` failed at the allocator call with:
  - `with variable ... not instantiated` at `verify_20260623_221032v_p062_derivative.c:45`
- After repairing the malformed `malloc_float_array` postcondition, `symexec` advanced to the loop and then failed with:
  - `Cannot derive the precondition of Memory Read.` at `verify_20260623_221032v_p062_derivative.c:64`

### Root Cause

- The staged bare spec defines:
  - `float_array (p n coeffs)` as an external predicate in C annotations.
  - In Coq, that predicate is encoded with integer-array memory (`IntArray.full`) and integer coefficient lists (`list Z`).
- The C program is a `float*` program:
  - it reads `xs[i]` as `float`
  - it writes `out.data[i - 1]` as `float`
  - it computes `(float)i * xs[i]`
- Under the current QCP workflow, symexec needs a readable/writable builtin array resource at the C level to justify those memory accesses.
- The current contract does not expose such a C-level builtin resource for `float*`; it exposes only the opaque external predicate `float_array`.
- The active repo rules also forbid solving this by changing the function contract or editing the staged bare spec in `deps/`.

### Why This Is A Contract/User-Decision Blocker

- The contract models the buffer as integer-list memory, while the executable program is a floating-point array program.
- Without changing the contract/spec layer, there is no sound annotation-only repair that lets symexec derive the loop read/write permissions for `xs[i]` and `out.data[i - 1]`.
- Any successful continuation would require at least one contract-side change, for example:
  - redefining the buffer predicate to a QCP-supported `float*` memory model, or
  - changing the function/spec interface to use a builtin array predicate that symexec can consume directly.

### Files/Examples Consulted

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/Applications_human/cnf_trans/cnf_trans.c`

Final Result: Fail
