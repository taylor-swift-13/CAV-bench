## Issues

- Symexec initially failed with `Lack of assertions in some paths for the loop` at `verify_20260617_14291924122_p055_fib.c:30`. Fixed by adding a predicate-first loop invariant for the rolling Fibonacci state: `a == fib_seq(i - 2)` and `b == fib_seq(i - 1)`, plus the preserved preconditions and `has_permission(&c)`.
- After adding the invariant, symexec failed with `cannot find the program variable c(332) in assertion`. Fixed by explicitly keeping the live local resource with `has_permission(&c)` in the loop invariant.
- `goal_check` then reported missing manual witnesses. Added proofs in `p055_fib_proof_manual.v` for:
  - `proof_of_p055_fib_safety_wit_4`
  - `proof_of_p055_fib_entail_wit_1`
  - `proof_of_p055_fib_entail_wit_2`
  - `proof_of_p055_fib_return_wit_1`
- For the `c` store weakening step in `proof_of_p055_fib_entail_wit_2`, used the standard lemma `store_int_undef_store_int` before cancelling the wildcard store.

## References Read

- Repo skill: `../skills/verify/SKILL.md`
- QCP skills:
  - `.agents/skills/verification-orchestrator/SKILL.md`
  - `.agents/skills/annotation-filling/SKILL.md`
  - `.agents/skills/annotation-checking/SKILL.md`
  - `.agents/skills/vc-checking/SKILL.md`
  - `.agents/skills/vc-proving/SKILL.md`
  - `.agents/skills/final-check/SKILL.md`
- QCP docs:
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/vc-proving/docs/reference-cases.md`
  - `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/vc-proving/docs/use-notes.md`
  - `.agents/skills/final-check/docs/use-notes.md`
  - `.agents/skills/final-check/docs/symexec-refresh.md`
  - `.agents/skills/final-check/docs/coq-compilation.md`
  - `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- Official examples consulted:
  - `QCP_examples/QCP_demos_LLM/majorityElement.c`
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_LLM/array_auto.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/div_test_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/Always_pos_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sll_split_while_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sll_merge_rel_proof_manual.v`

Final Result: Success
