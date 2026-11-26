# Issues — p025_factorize

Target function: `p025_factorize` (trial-division prime factorization returning a
freshly allocated `IntArray {int* data; int size;}` of prime factors, ascending).

Contract (unchanged, given in the staged C) uses external Rocq predicates from the
read-only deps `deps/p025_factorize.v`:
- `problem_25_pre n0` = `True`
- `problem_25_spec n0 out` = `Sorted Z.le out /\ zprod out = n0 /\ Forall zprime out`
- `factorize_loop_state n0 n i factors` = trial-division loop invariant.

Only verification annotation added: one `Inv Assert` loop invariant on the `for` loop.
Original program body and function `Require`/`Ensure` left byte-for-byte unchanged.

## Reference examples consulted
- Annotation style / array building: `QCP_examples/QCP_demos_LLM/chars.c`,
  `test_write.c` (undef_full -> seg/full + undef_seg pattern), `sum.c` (for-loop
  `Inv Assert`), `majorityElement.c` and `sortArray3.c` (`for (int i=...)` invariant
  placement, `exists` in invariant).
- Proof tactics: `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
  (`pre_process`, `sep_apply undef_full_to_undef_seg`, `seg_empty`, `split_pure_spatial`,
  `entailer!`, `split_pures`, `dump_pre_spatial`) and `majorityElement_proof_manual.v`
  (`Exists`, `split_pure_spatial`, `cancel`).
- Array predicate lemmas: `SeparationLogic/SeparationLogic/ArrayLibCore.v`
  (`IntArray.undef_full_to_undef_seg`, `IntArray.seg_empty`, `Zlength_app/cons/nil`).

## Issues encountered and resolutions

1. symexec `cannot find the program variable out(...) in assertion ... @pre`.
   Cause: `out@pre` is invalid — `out` is a function-local (declared inside the body),
   so it has no pre-state. Fix: dropped `out == out@pre`; `out` is referenced by its
   current value (it is not reassigned in the loop).

2. `return_wit_1` required `out <> 0` in its post but the invariant did not carry it,
   and it is not among the loop-head hypotheses. Fix: added `out != 0` to the loop
   invariant. It holds at loop entry because `malloc_int_array_struct` ensures
   `__return != 0` (hypothesis `retval <> 0` in `entail_wit_1`), and `out` is never
   changed inside the loop, so it is preserved and available at return.

3. Empty `proof_manual.v` after the first (failed) symexec run: symexec refuses to
   overwrite an existing manual file ("manual proof file not updated ... already exists").
   Fix: deleted the stale empty manual file and re-ran symexec to regenerate the four
   `Admitted` witness stubs.

4. `simpl` unfolded `Z.mul x 1` into a raw `match` (classic Coq issue), breaking `ring`
   ("not a valid ring equation"). Fix: proved `zprod_nil`/`zprod_cons` by `reflexivity`
   and used `simpl app` + those lemmas + `ring` for `zprod_snoc`.

5. `Sorted` not in scope with the generated proof_manual imports. Fix: added exactly one
   standard-library import `Require Import Coq.Sorting.Sorted.` (the deps spec itself
   uses `Sorted`; all other needed lemmas — `Z.rem_divide`, `Z.quot_rem`,
   `Z.rem_bound_pos`, `Z.mod_divide`, `Z.divide_trans`, `Nat2Z.inj_mod`, `Nat.mod_small`,
   etc. — were already transitively available). No VC statement was changed.

## Manual proof obligations (all discharged with real proofs, no Admitted/Axiom)
- `entail_wit_1`  : loop initialization — `factorize_loop_state n0 n0 2 nil`, empty
  seg via `IntArray.seg_empty`, `undef_full -> undef_seg`.
- `entail_wit_2_1`: preservation, branch `n % i == 0` (found factor `i`). Key content:
  `zprime i` (helper `prime_i`: any divisor of `i` divides `n`, contradicting
  `no_small_factor n i`), `zprod`/`Sorted`/`Forall` snoc lemmas, `no_small_factor (n÷i) i`.
- `entail_wit_2_2`: preservation, branch `n % i != 0` (advance `i`). Key content:
  `i*i <= n` from the loop guard `i <= n÷i` (via `Z.quot_rem` + `Z.rem_bound_pos`),
  `no_small_factor n (i+1)` from `no_small_factor n i` and `n % i != 0`.
- `return_wit_1`  : post-loop — `problem_25_spec n0 (factors ++ [n])`. Key content:
  `zprime n` (helper `prime_final`: from exit `i > n÷i` derive `n < i*i`; any divisor
  `d>=i` has cofactor `n/d < i` and `>=2`, contradicting `no_small_factor n i`).

Helper lemmas proved in `proof_manual.v`: `zprod_nil`, `zprod_cons`, `zprod_snoc`,
`Forall_le_trans`, `sorted_le_snoc`, `rem_zero_quot`, `zprime_of_no_div`, `prime_i`,
`prime_final` (9), plus the 4 witnesses = 13 `Qed`, 0 `Admitted`/`Axiom`.

## Final-check
Dependency-ordered coqc all exit 0:
`deps/p025_factorize.v -> _goal.v -> _proof_auto.v -> _proof_manual.v -> _goal_check.v`.
proof_auto.v keeps its QCP-generated `Admitted` safety/partial_solve stubs (normal
QCP output, not edited). Re-running symexec regenerates byte-identical
goal/proof_auto/goal_check and preserves the filled proof_manual.
