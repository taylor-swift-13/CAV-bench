# Issues

- Initial parser blocker:
  `symexec` failed on `#include <...>` at `QCP_examples/CAV/verify_20260713_04331720006_p035_max_element/verify_20260713_04331720006_p035_max_element.c:1:9` with `bison: syntax error, unexpected PT_LESS`.
  Fix applied: removed system-angle includes and kept QCP bare includes only.

- Float memory-spec blocker:
  After the include fix, unannotated symexec ran, but adding any meaningful contract for `float *l` hit a type-system boundary.
  Evidence:
  `Require emp` led to `Cannot derive the precondition of Memory Read.` at `.../verify_20260713_04331720006_p035_max_element.c:11:2`, so the function body does require an explicit readable-memory spec for `l[i]`.
  `Require l_size == 1 && store(l, x)` led to `Cannot unify types fp32 and Z` at `.../verify_20260713_04331720006_p035_max_element.c:5:0`.
  `Require l_size == 1 && store(l, float, x)` led to the same `Cannot unify types fp32 and Z`.
  `Require l_size == 1 && store_float(l, x)` led to `Use of undeclared identifier 'store_float'`.

- Read-only audit of allowed QCP docs/examples found no float array/store support:
  searched `tutorial/`, `QCP_examples/stdlib/`, `SeparationLogic/stdlib/`, allowed example directories, and current mirror headers;
  found only `IntArray`, `UIntArray`, `PtrArray`, `store_int`, generic `store(..., int, ...)`, and related integer/pointer predicates;
  found no `FloatArray`, `store_float`, `has_float_permission`, `fp32` annotation examples, or `Float` separation-logic pointsto constructors in the allowed sources.

- contract_program_mismatch_blocker:
  The original program semantics are "return the maximum element of a float array with sentinel initialization `-10000`".
  Under the required official QCP workflow and allowed read-only sources for this run, there is no available float-memory predicate or float ghost-value annotation pattern to state the necessary readable array contract for `float *l`, nor to connect `__return` to float array contents.
  This is not a local proof-gap or missing invariant: the required contract cannot be expressed within the permitted official workflow surface for this case.
  Relevant paths:
  `QCP_examples/CAV/verify_20260713_04331720006_p035_max_element/verify_20260713_04331720006_p035_max_element.c`
  `QCP_examples/CAV/verify_20260713_04331720006_p035_max_element/int_array_def.h`
  `QCP_examples/CAV/verify_20260713_04331720006_p035_max_element/ptr_array2_def.h`
  `SeparationLogic/examples/CAV/verify_20260713_04331720006_p035_max_element/deps/p035_max_element.v`
  This case must return to Contract/user decision: either provide an official float-spec workflow/predicate set for this benchmark, or change the target contract/program representation to a supported integer encoding.

Reference reads used:
- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/group-worker-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-guide.md`
- `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
- `.agents/skills/annotation-filling/docs/array-string-guide.md`
- `.agents/skills/group-worker-proving/docs/*.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/LLM_bench/Data_structures/priority_queue/priority_queue.c`
- `SeparationLogic/examples/LLM_bench/Data_structures/priority_queue/priority_queue_lib.v`
- `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c`
- `QCP_examples/LLM_bench/Algorithms/sliding_window_maximum/sliding_window_maximum.c`

Final Result: Fail
