# Issues

## Resolved

- QCP rejected system angle includes at `verify_20260713_02452012865_p022_filter_integers.c:1`. Replaced the active mirror includes with bare QCP verification headers.
- QCP rejected the `(size_t)` allocation cast. Replaced it with a verifier-supported allocation expression and added a typed `malloc` contract for the integer buffer.
- QCP rejected `out.data[out.size++]`. Split it into `out.data[out.size] = ...; out.size++;`.

## Verification Notes

- Symexec reached the end of `p022_filter_integers`.
- `p022_filter_integers_proof_manual.v` is empty; there are no manual obligations.
- Dependency-ordered Coq checks passed for deps, goal, proof_auto, proof_manual, and goal_check.
- Structural scans found no `Admitted.`, extra `Axiom`, diagnostic split goals, or forbidden lemma use.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/`
- `.agents/skills/annotation-filling/`
- `.agents/skills/annotation-checking/`
- `.agents/skills/vc-checking/`
- `.agents/skills/group-worker-proving/`
- `.agents/skills/final-check/`
- Allowed QCP examples: `QCP_examples/QCP_demos_LLM/array_auto.c`, `QCP_examples/QCP_demos_LLM/kmp_rel.c`, `QCP_examples/QCP_demos_LLM/2DIntArray.c`, `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`, `QCP_examples/QCP_demos_LLM/sortArray3.c`, `QCP_examples/LLM_bench/Algorithms/sort_point/sort_point.c`
