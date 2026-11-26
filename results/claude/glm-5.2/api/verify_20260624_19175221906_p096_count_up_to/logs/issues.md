# Issues for p096_count_up_to

## Problem summary

The function `p096_count_up_to(n)` returns an `IntArray` containing all primes less than `n`,
implemented via a sieve where for each candidate `i`, primality is checked by trial-dividing
by already-collected primes `data[0..output_size-1]` while `data[j] <= i/data[j]`.

## Annotation

Two `Inv Assert`s were added:

- outer `for` loop carries `result : list Z` with `count_up_to_state(i, result)`
  (all primes in `[2,i)`).
- inner `for` loop carries `prime_test_state(i, result, j, isp)` (the running flag
  `isp` records whether any tested divisor divides `i`).

`output_size` is `Zlength(result)` and is bounded by `i - 2`.

## Proof

`proof_manual.v` provides the following helper machinery (all proved, no `Admitted` / `Axiom`):

- `Znth_In_aux`, `In_Znth_aux`: connect `Znth`/`In` characterizations of a list.
- `sorted_lt_head_le`, `sorted_lt_nth_lt`, `sorted_lt_Znth_mono`: monotonicity of
  `Znth` on `Sorted Z.lt` lists.
- `sqrt_le_div`: for `p > 0`, `p*p <= i -> p <= i/p`.
- `exists_prime_divisor`: every `n >= 2` has a prime divisor (proved by well-founded
  induction on `Z.to_nat n`).
- `prime_from_no_small_prime`: number-theory glue — if no prime `p <= sqrt(i)` divides
  `i`, then `i` is prime.
- `prime_i_from_test_full`: case for the inner loop exit `j = output_size`
  (every prime `< i` is in `result` and we have tested them).
- `prime_i_from_test_partial`: case for the inner loop exit `result[j] > i / result[j]`,
  using sorted monotonicity to rule out primes at index `k >= j`.
- `count_up_to_state_extend_prime` / `count_up_to_state_extend_composite`:
  invariant transitions when `i` is prime / non-prime.
- `znth_pos_2`: every element of `result` is `>= 2`, so dividing by it is safe.

The witness proofs:

- `safety_wit_10` / `safety_wit_11`: discharge `Znth j result 0 <> 0` from `znth_pos_2`.
- `entail_wit_1`: initial invariant for `result = nil`, `i = 2`.
- `entail_wit_2`: enter inner loop with fresh `prime_test_state(i, result, 0, 1)`.
- `entail_wit_3_1` / `entail_wit_3_2`: inner loop step, both branches of `i mod data[j]`.
  Uses `Z.rem_mod_nonneg` / `Z.quot_div_nonneg` to bridge the C-side `%` / `÷`
  (`Z.rem` / `Z.quot`) and the spec-side `mod` / `/` (`Z.modulo` / `Z.div`).
- `entail_wit_4_1`: first iteration appending `i = 2` to an empty `result`.
- `entail_wit_4_2` / `entail_wit_4_3`: prime case, append `i` to `result`.
- `entail_wit_4_4` / `entail_wit_4_5`: composite case, `result` unchanged.
- `return_wit_1` / `return_wit_2`: produce `problem_96_spec(n, output_l)` at function
  exit, including the `n_pre <= 2` early-exit case which yields `result = nil`.

## Notes

- The C `%` and `÷` notations are `Z.rem` / `Z.quot`, while the deps spec
  `count_up_to_state` / `prime_test_state` use `Z.modulo` / `Z.div`. The proof
  bridges them with `Z.rem_mod_nonneg` and `Z.quot_div_nonneg` on the
  divisor positivity guaranteed by `znth_pos_2`.
- `Z.div_mod` / `Z.mod_pos_bound` plus `nia` are used to prove
  `result[j] > i / result[j] -> result[j] * result[j] > i`.

## Reference examples consulted

- `QCP_examples/CAV/verify_20260618_16022725145_p025_factorize/*` (similar IntArray
  malloc/seg/undef_seg shape).
- `QCP_examples/QCP_demos_LLM/sortArray.c` (nested-loop `Inv Assert` style).
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`.
- `.agents/skills/annotation-filling/docs/annotation-rules.md`.

Final-check sequence (deps -> goal -> proof_auto -> proof_manual -> goal_check)
all pass with no `Admitted` / `Axiom`.
