Issue 1: Missing semantic definition for external Coq symbol `Zabs`

- Location: `../mid/humaneval/p097_multiply.c` extern declaration and postcondition.
- Contract text used for the mathematical effect is `__return == (Zabs(a) % 10) * (Zabs(b) % 10)`.
- The eval artifacts do not include a companion file `../mid/humaneval/p097_multiply.v`; therefore the semantic meaning of `Zabs` is not defined in the visible eval inputs.
- Under the repo eval skill and `spec-quality-checklist.md`, an external Coq function that carries functional semantics must have an available definition-only meaning. Without that, the postcondition does not fully characterize the target behavior.

Issue 2: Requested QCP guidance file is missing

- Requested path: `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- Result: path not present in this workspace, so that required guidance could not be read exactly as requested before judging.
