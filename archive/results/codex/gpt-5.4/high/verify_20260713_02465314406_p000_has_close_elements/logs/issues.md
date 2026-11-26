# Issues

## contract_program_mismatch_blocker

- Failure gate: symbolic execution cannot be made to pass for the staged `float*` program in the current QCP mirror without changing the program to a different supported type model.
- Target file: `QCP_examples/CAV/verify_20260713_02465314406_p000_has_close_elements/verify_20260713_02465314406_p000_has_close_elements.c`
- Key commands and evidence:
  - Original staged file with system headers:
    - `linux-binary/symexec ... --input-file=QCP_examples/CAV/verify_20260713_02465314406_p000_has_close_elements/verify_20260713_02465314406_p000_has_close_elements.c --no-exec-info`
    - Error: `bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT ...:1:9`
  - After temporary parser-normalization for diagnosis:
    - Replaced C99 `bool/true/false` with `int/1/0`, removed system headers, added local `abs`, tried `IntArray::full_shape(numbers, numbers_size)`.
    - Symexec then reached function body and failed at the actual memory read:
    - Error: `Cannot derive the precondition of Memory Read. ...:59:12`
- Why this is a blocker:
  - The current QCP mirror exposes array/resource support only for integer and character families:
    - `QCP_examples/.../int_array_def.h`
    - `QCP_examples/.../char_array_def.h`
    - `QCP_examples/QCP_demos_LLM/array_shape.strategies`
  - Repository-wide search under the allowed scopes found no `FloatArray`, `DoubleArray`, `F32`, `F64`, or float-specific memory strategy/token.
  - `tutorial/T2-1 内存操作有关的规约标注.md` lists supported base memory types for `store/has_permission`, and `float` is not among them.
  - Because `numbers` has type `float *`, the verifier has no supported memory predicate or low-level token that can justify `numbers[i]` / `numbers[j]` reads while preserving the original program semantics.
- Why this cannot be repaired by annotation/proof alone:
  - Converting the function to an `int *` / integer-array model, or replacing the `abs(numbers[i] - numbers[j])` computation with a different supported arithmetic model, would change the original executable program semantics.
  - Leaving the program as `float *` leaves no supported QCP resource model to discharge the memory-read preconditions.
  - This is therefore not a missing invariant or helper-lemma issue; it requires Contract/user decision on how the case should be modeled in a QCP-supported type system.
- Relevant official references read before diagnosis:
  - `../skills/verify/SKILL.md`
  - `.agents/skills/{verification-orchestrator,annotation-filling,annotation-checking,vc-checking,group-worker-proving,final-check}/SKILL.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/annotation-filling/docs/{annotation-guide,pure-proposition-predicates,array-string-guide}.md`
  - `.agents/skills/group-worker-proving/docs/{coq-tooling-policy,separation-logic-whole-proof-tactics,refinement-proof-tactics,pure-proposition-proof-patterns,reference-cases}.md`
  - `.agents/skills/final-check/docs/final-check-guide.md`

Final Result: Fail
