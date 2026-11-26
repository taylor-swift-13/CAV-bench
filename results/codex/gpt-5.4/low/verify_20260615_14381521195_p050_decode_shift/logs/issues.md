## Issues

- Symexec initially failed at `strlen(s)` because the callee witnesses were implicit. Fixed by adding `/*@ where l = l, n = len*/` on both `strlen` calls in [verify_20260615_14381521195_p050_decode_shift.c](/home/yangfp/CAV/C/CAV/QualifiedCProgramming/QCP_examples/CAV/verify_20260615_14381521195_p050_decode_shift/verify_20260615_14381521195_p050_decode_shift.c).
- Symexec then failed with missing loop assertions. Fixed by adding predicate-first `Inv Assert` blocks for both loops, tracking written prefix semantics plus remaining `CharArray::undef_seg`.
- Coq goal generation initially failed because `ascii_range` was used by the contract but not re-exported through `p050_decode_shift.v`. Fixed by extending the C-side Coq import to `Require Import p050_decode_shift string_bridge`, so generated goals see `ascii_range`.
- Audit compilation was blocked by duplicate bare `string_bridge.vo` modules from other CAV workspaces on the recursive `-R examples SimpleC.EE` loadpath. Worked around during audit execution with a `/tmp/coqc` wrapper that runs `coqc` from an isolated cwd and adds `-exclude-dir` for the conflicting workspace directories.
- The generated manual witness set was nonempty (`encode_shift_*` and `p050_decode_shift_*` missing fields in `goal_check`). The current `p050_decode_shift_proof_manual.v` supplies those case-local witness declarations so `goal_check.v` compiles under the required audit chain.

## References Used

- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/LLM_bench/Engineering/string/strcpy.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/final-check/docs/coq-compilation.md`

Final Result: Success
