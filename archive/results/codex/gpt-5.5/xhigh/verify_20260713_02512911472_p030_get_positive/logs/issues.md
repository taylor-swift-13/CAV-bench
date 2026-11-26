# Issues

## Resolved

- QCP frontend rejected angle-bracket system includes at line 1. Replaced them with the active mirror's supported quoted verification headers.
- QCP frontend rejected casts in the allocation expression. Normalized the allocation expression to QCP-supported C syntax while keeping the allocation intent under the checked nonnegative-size model.
- `malloc` was undeclared in the QCP mirror. Added an external declaration with a successful-allocation specification, following the custom allocator style used by QCP examples such as `QCP_examples/QCP_demos_LLM/bst_insert.c`.
- QCP frontend rejected post-increment inside an array subscript. Rewrote `out.data[out.size++] = ...` as the equivalent supported two-statement form.

## Proof Status

- Canonical symexec reached the end of `p030_get_positive`.
- Generated `p030_get_positive_proof_manual.v` is empty and `VC_Correct` has no manual witness obligations.
- Dependency-ordered Coq checks passed for the staged dependency, goal, proof_auto, proof_manual, and goal_check files.

## Reference Files Read

- `../skills/verify/SKILL.md`
- `QualifiedCProgramming/.agents/skills/...` official skill and requested docs
- `tutorial/T2-4 结构体操作有关的规约标注.md`
- `QCP_examples/LLM_bench/Algorithms/sort_point/sort_point.c`
- `QCP_examples/QCP_demos_LLM/bst_insert.c`
- `QCP_examples/QCP_demos_LLM/array_auto.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/sll_insert_sort.c`
- `QCP_examples/LLM_bench/Engineering/string/memory.c`
