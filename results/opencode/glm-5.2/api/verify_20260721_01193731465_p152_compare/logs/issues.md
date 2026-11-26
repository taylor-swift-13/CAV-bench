# Issues Log — p152_compare

## Case
- Input C: `QCP_examples/CAV/verify_20260721_01193731465_p152_compare/verify_20260721_01193731465_p152_compare.c`
- Target function: `p152_compare`
- Spec deps: `SeparationLogic/examples/CAV/verify_20260721_01193731465_p152_compare/deps/p152_compare.v` (read-only)

## Program summary
`p152_compare(game, game_size, guess, guess_size)` allocates an `IntArray` struct,
fills `data[i] = abs(game[i] - guess[i])` for `i = 0..n-1` (where `n = min(game_size, guess_size)`),
and returns the struct. Since `game_size == guess_size` (precondition), `n == game_size`.

## Annotation work
The C file shipped with function-level `Require`/`Ensure` (unchanged) but no loop invariant.
Added one `Inv Assert` before the `for` loop, modeled on the `array_vector_sum` / `memset`
patterns from `QCP_examples/QCP_demos_LLM/array_cases.c`:

- `exists output_l` tracking the prefix written so far (`IntArray::seg` for written prefix,
  `IntArray::undef_seg` for unwritten suffix).
- Logical content: `forall k, 0 <= k < i -> output_l[k] == Zabs(game_l[k] - guess_l[k])`.
- Carried preconditions (`problem_152_pre`, `compare_int_range`, length facts, range bounds).
- Added `out != 0 && data != 0` to the invariant so the return witness can discharge
  the `Ensure` non-nullness obligations (these come from `malloc_int_array_struct` /
  `malloc_int_array` guarantees).

### Reference examples used
- `QCP_examples/QCP_demos_LLM/array_cases.c` — `array_vector_sum`, `pointwise_mul`, `memset`
  (loop invariant with `seg`/`undef_seg` and existential output list).
- `QCP_examples/QCP_demos_LLM/simple_arith/abs_goal.v` + `abs_proof_manual.v` — abs return
  witness proofs using `Z.abs_eq` / `Z.abs_neq`.

## Key issue 1 — annotation parse error
- **Symptom**: `bison: syntax error, unexpected PT_IDENT ... at line 96:18` on first symexec run.
- **Cause**: Used space-separated `Znth k output_l 0` in the C annotation. QCP annotation
  syntax requires either `l[k]` bracket notation or `Znth(k, l, 0)` paren-comma form.
- **Fix**: Switched to `output_l[k]` / `game_l[k]` / `guess_l[k]` bracket notation and
  `Zabs(...)` for the absolute value.

## Key issue 2 — symexec manual file not regenerated
- **Symptom**: `Warning: manual proof file not updated. file open failed or file already exists.`
- **Cause**: The first (failed) symexec run created an empty `p152_compare_proof_manual.v`.
  Symexec refuses to overwrite an existing manual file.
- **Fix**: Deleted the empty manual file and re-ran symexec.

## Key issue 3 — `out <> 0` / `data <> 0` missing from return witness
- **Symptom**: `return_wit_1` RHS requires `out <> 0` and `data <> 0`, but the invariant
  did not carry these facts.
- **Fix**: Added `out != 0 && data != 0` to the loop invariant (guaranteed by
  `malloc_int_array_struct` / `malloc_int_array` postconditions and the dead null-check branch).

## Manual VCs (7 total)
All in `p152_compare_proof_manual.v`:

1. `abs_return_wit_1` — `x >= 0 => x = Zabs(x)` via `Z.abs_eq`.
2. `abs_return_wit_2` — `x < 0 => -x = Zabs(x)` via `Z.abs_neq`.
3. `p152_compare_safety_wit_5` — subtraction safety: instantiate `compare_int_range` with `i`
   to get `INT_MIN < Znth i game_l 0 - Znth i guess_l 0 <= INT_MAX`.
4. `p152_compare_entail_wit_1` — loop entry: `undef_full` → `undef_seg` + `seg_empty`,
   witness `output_l = nil`.
5. `p152_compare_entail_wit_2` — loop body: witness `output_l = output_l_2 ++ [retval]`,
   forall via `app_Znth1` / `app_Znth2`.
6. `p152_compare_return_wit_1` — return: `seg_to_full` + `undef_seg_empty`,
   witness `output_l = output_l_2`, prove `problem_152_spec` by unfolding.
7. `p152_compare_partial_solve_wit_5_pure` — same as safety_wit_5 (abs call precondition).

## Proof issues encountered and resolved
- `split_pure_spatial` fails when RHS is purely pure (no spatial part). Fixed by using
  `split_pures` directly for safety witnesses.
- `subst i` does not rewrite inside spatial resources (custom `**` / `|->` notation).
  Fixed by using `rewrite Hi in *` (following `array_vector_sum_return_wit_1` demo).
- `cancel` only cancels explicitly listed resources; struct-field and stack-variable
  resources (`out->size`, `out->data`, `n`) need `cancel.` (no-arg) to frame out.
- `guess_size_pre` vs `game_size_pre` mismatch in `entail_wit_1`: resolved by rewriting
  `guess_size_pre` to `game_size_pre` using the equality hypothesis before spatial matching.

## Final state
- symexec: success
- deps → goal → proof_auto → proof_manual → goal_check: all compile
- No `Admitted` in `proof_manual.v`; no extra `Axiom` introduced
