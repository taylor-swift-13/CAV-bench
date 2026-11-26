## Issues

- `symexec` initially failed at the `strlen` call because the staged C omitted a `where` binding for callee spec variables. Fixed by adding `/*@ where l = l, n = len */` at the call site.
- `symexec` then failed on the primality loop because no invariant was present. Fixed by adding a predicate-first invariant based on `prime_prefix`.
- Follow-up VC/proof gaps required strengthening the invariant with:
  - `i <= 46340` to keep `i * i` within `int`
  - `str == str@pre` to bridge return-state array ownership
  - `2 <= len` to prove the positive-prime postcondition on loop exit
- Reference cases/docs used:
  - `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- Final state:
  - `symexec` reaches EOF
  - manual proofs compile
  - `goal_check` compiles
  - audit passes

Final Result: Success
