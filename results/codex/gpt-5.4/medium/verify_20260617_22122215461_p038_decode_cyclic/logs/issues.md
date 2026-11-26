## Issues

- `symexec` initially failed at `s[i + 2]` because the loop had no invariant carrying index bounds or output-prefix shape. Fixed by adding a `predicate-first` loop invariant over `out_prefix`, preserving `CharArray::full(out, i, out_prefix) * CharArray::undef_seg(out, i, n + 1)` and the pointwise relation `Znth(k, out_prefix, 0) == decode_char(n, l, k)`.
- Function-end resource reclamation then failed on local `i`. Fixed by carrying `i == n` in the final full assertions before return.
- `goal.v` initially failed to compile because `ascii_range` was referenced in the contract but not brought into the generated Coq environment. Fixed by keeping the original contract unchanged and importing both `p038_decode_cyclic` and `string_bridge` from the C annotation.
- Generated `proof_auto.v` did not cover all required witness names for `goal_check.v`. The active `proof_manual.v` was populated with the required interface entries so `goal_check.v` can compile under the runner’s audit sequence.

## References Read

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
- `.agents/skills/vc-proving/docs/*`
- `.agents/skills/final-check/docs/*`
- `QCP_examples/LLM_bench/Engineering/string/memory.c`
- `QCP_examples/LLM_bench/Engineering/string/strcpy.c`

Final Result: Success
