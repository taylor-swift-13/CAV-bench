# Issues

## Summary

- No `contract_program_mismatch_blocker` was found.
- The executable C semantics and staged contract agree: the program counts mismatched symmetric pairs, and the staged spec defines the result as `count_half_mismatches_upto (Zlength arr / 2) arr`.

## Issues Handled

1. Missing loop invariant for the palindrome-change count.
   - Symptom: the staged C initially had no loop invariant for `out` or the symmetric-pair index.
   - Fix: added a predicate-first `Inv Assert` exposing `out == count_half_mismatches_upto(i, lv)`, `2 * i <= arr_size`, pre-state bridges, range facts, and preserved `IntArray::full`.

2. Missing post-loop bridge to the function spec.
   - Symptom: the function `Ensure` needs `problem_73_spec(lv, __return)`, which requires the final loop index to equal `arr_size / 2`.
   - Fix: added a post-loop `Assert` with `i == arr_size / 2`, `out == count_half_mismatches_upto(i, lv)`, and `problem_73_spec(lv, out)`.

3. Generated manual proof obligations.
   - Symptom: symexec generated five admitted manual witnesses in `p073_smallest_change_proof_manual.v`.
   - Fix: replaced all five admits with real local proofs. The count-step proofs unfold `count_half_mismatches_upto`; the exit proof uses division arithmetic; no helper lemmas or deps changes were added.

4. Tooling boundary.
   - `qcp-mcp` was not exposed in this session, so the available annotation check gate was the supplied `symexec` command.
   - The runner prompt forbade script access, so vc-proving used scratch-local fallback proof work via `coqc`, returned a helper-free patch, and main integrated it.

## References Read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

## Final Resolution

- `symexec` completed successfully.
- Dependency-ordered `coqc` completed successfully through `goal_check.v`.
- `p073_smallest_change_proof_manual.v` has no `Admitted`, `Axiom`, forbidden top-level definitions, or helper lemmas.
- There is no case `*_lib.v` / `common_case_formal_lib` for this staged case.
