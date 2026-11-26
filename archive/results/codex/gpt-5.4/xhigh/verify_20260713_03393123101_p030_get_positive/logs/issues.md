# Issues

## contract_program_mismatch_blocker

- Failure gate: the current official QCP workflow available in-scope cannot express the original program semantics of this case without changing them.
- Active C: `QCP_examples/CAV/verify_20260713_03393123101_p030_get_positive/verify_20260713_03393123101_p030_get_positive.c`
- Active Coq dir: `SeparationLogic/examples/CAV/verify_20260713_03393123101_p030_get_positive`
- Read-only deps: `SeparationLogic/examples/CAV/verify_20260713_03393123101_p030_get_positive/deps/p030_get_positive.v`

## Symexec evidence

- Original runner command on the original active C exited with code `1`.
- Key error:
  `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT in ...verify_20260713_03393123101_p030_get_positive.c:1:9`
- This shows the staged source is not directly consumable by the QCP parser because of system-header includes such as `<stdbool.h>`.

- A temporary parser-only probe was then run on the same active C path after removing the system headers and adding the weakest possible probe declarations/specs, only to expose the next verification boundary.
- The same runner symexec command then exited with code `1`.
- Key error:
  `fatal error: cannot read value of program variable out(337): no matching data_at in current assertion in ...verify_20260713_03393123101_p030_get_positive.c:24:8`
- The probe C changes were reverted after the investigation.
- Probe backup was saved at:
  `SeparationLogic/examples/CAV/verify_20260713_03393123101_p030_get_positive/.tmp/verify_20260713_03393123101_p030_get_positive.c.orig`

## Why this is a confirmed blocker

- `tutorial/T2-1 内存操作有关的规约标注.md` lists supported basic `store`/`has_permission` memory types as integer and pointer families only; `float` is not listed.
- In the allowed official examples and headers, available array resources are `IntArray`, `UIntArray`, `CharArray`, pointer-array variants, and struct-specific predicates. No `FloatArray` or float-array memory predicate exists.
- In the allowed official strategy files, the searchable low-level type tags are `I32`, `U32`, `I8`, `PTR`, and struct-field compositions. No `F32`, `F64`, or float-specific type tag exists.
- The read-only staged bare spec dependency `deps/p030_get_positive.v` contains no case-specific float predicate or float-array declaration, and the deps directory is explicitly read-only.
- The original program semantics require a contract that can simultaneously describe:
  readable contiguous input `float` array `l[0..l_size)`,
  writable allocated output `float` array `out.data[0..out.size)`,
  and value-level filter semantics preserving exactly the positive float elements in order.
- Under the current official QCP workflow boundaries for this run, any admissible contract would have to either:
  drop the float value semantics entirely,
  model the arrays as opaque shape-only memory,
  or re-encode float cells as integer/byte resources not sanctioned by the available official float support.
- Each of those options changes or weakens the original program semantics. That is why this is a `contract_program_mismatch_blocker`, not a normal annotation/proof gap.

## References consulted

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
- `.agents/skills/group-worker-proving/docs/reference-cases.md`
- `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
- `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
- `.agents/skills/final-check/docs/final-check-guide.md`
- `QCP_examples/QCP_demos_LLM/2DIntArray.c`
- `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/Applications_human/cnf_trans/cnf_trans.c`
- `QCP_examples/Applications_human/fme/fme.c`
- `QCP_examples/QCP_demos_LLM/avl_insert.c`
- `tutorial/T1-1 描述C函数安全性的规约标注.md`
- `tutorial/T1-2 用断言标注辅助验证.md`
- `tutorial/T2-1 内存操作有关的规约标注.md`
- `tutorial/T2-4 结构体操作有关的规约标注.md`
- `tutorial/T4-2 在规约或断言中使用新定义的分离逻辑谓词.md`

## Cleanup

- Reverted the temporary probe edits in the active C file.
- Removed the zero-byte generated target `.v` files created by the failed probe run.

Final Result: Fail
