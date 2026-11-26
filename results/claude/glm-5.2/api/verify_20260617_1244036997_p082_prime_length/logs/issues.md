# Issues

## Summary
- Initial audit failed at symbolic execution because the loop lacked an `Inv Assert`.
- Added a predicate-first loop invariant for trial division over the string length, preserving the input `CharArray::full` resource and tracking `prime_prefix(i, len)`.
- Strengthened the invariant with the original length bounds and `2 <= len` on the post-`n < 2` branch, and tightened `i <= 46340` to make the loop-step square-overflow VC provable for `i + 1`.
- Manual VCs required arithmetic and prime-spec proofs for:
  - loop multiplication safety (`safety_wit_4`),
  - invariant initialization (`prime_prefix 2 len`),
  - invariant preservation (`prime_prefix (i + 1) len`),
  - the three returns (`1` for prime length, `0` for composite/divisor branch, `0` for length below 2).

## Key diagnostics
- Symexec before annotation: `Lack of assertions in some paths for the loop!` at the `for` loop.
- First final-check after symexec exposed missing manual witnesses in `goal_check.v`, starting with `proof_of_p082_prime_length_safety_wit_4`.
- During proving, the `i <= 46341` invariant was insufficient to prove `((i + 1) * (i + 1)) <= INT_MAX`; changing it to `i <= 46340` fixed the generated VC.

## Resolution
- Updated active annotated C:
  `QCP_examples/CAV/verify_20260617_1244036997_p082_prime_length/verify_20260617_1244036997_p082_prime_length.c`
- Updated manual proof:
  `SeparationLogic/examples/CAV/verify_20260617_1244036997_p082_prime_length/p082_prime_length_proof_manual.v`
- Required audit script returned success.

## References read
- Repo-level verify skill and required QCP official skill/docs from `.agents/skills/`.
- Related official examples/docs consulted for loop invariant and proof style:
  - `QCP_examples/QCP_demos_LLM/chars.c`
  - `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/sll_proof_manual.v` (via vc-proving docs excerpt)
  - `SeparationLogic/examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum_proof_manual.v` (found as predicate-first/math-spec reference)
