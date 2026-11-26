# Issues for verify_20260623_11433410842_p058_common

## Annotation iteration

1. **`contains` invariant**: Added `Inv Assert` plus a return-branch `Assert` mirroring `p026_remove_duplicates`'s `contains` pattern (`l = app(pre, suf)`, prefix non-contains).
2. **Full↔seg conversion at `contains(l2, ...)`**: `contains` requires `IntArray::seg`, but `l2` is held as `IntArray::full`. Inserted a pair of `which implies` blocks inside the main loop (`!in_output` branch) to flip full→seg before the call and seg→full after, matching the call-site predicate exactly.
3. **Main loop invariant**: Predicate-first invariant ties `output_l = common_values(sublist 0 i input_l1) input_l2` (via `common_first_loop`), keeps partial `IntArray::seg` plus `IntArray::undef_seg` for the output buffer, and carries `out != 0`, `data != 0`, the length pure facts (`l1_size == Zlength input_l1` etc.), and the `INT_MAX` bounds so that the contains/sort_int_array calls and the function postcondition all unify without further casts.

## Symbolic execution failures

1. `Cannot derive the precondition of function contains`: triggered by passing `IntArray::full(l2, ...)` to a `seg`-expecting callee; fixed with the `which implies` pair described above.
2. `Fail to Remove Memory Permission of i`: caused by a pre-`return` `Assert` block that dropped tracking of the loop counter `i`'s local store. Removed that redundant `Assert`; the function postcondition is reached directly from the post-`sort_int_array` state.

## Proof gotchas

- Inside the QCP `sac`/`sets`/`string` scopes, `[x]` resolves to a predicate notation, not list cons. Witness lists must therefore be written as `(x :: nil)`.
- The QCP-generated `*_pure` witnesses required `0 <= l2_size` and `l2_size < INT_MAX` as pure facts at the `contains(l2, ...)` call site; these now live in the loop invariant.
- The main `return_wit_1` obligation rests on two new helper lemmas added to `proof_manual.v`:
  - `common_values_in_iff`: `In x (common_values l1 l2) <-> In x l1 /\ In x l2`.
  - `common_values_nodup`: `NoDup (common_values l1 l2)`.
  Both are proved by a generalized `common_values_aux` invariant (`In`-characterization and `NoDup` preservation) over the accumulator, together with `common_values_aux_app` (split on `rest`). The final `problem_58_spec` follows from these plus `Permutation_in`, `Permutation_NoDup`, and the `sorted_int_list_by 1` fact yielded by `sort_int_array`.
- `entail_wit_3` (the `contains` step case) is not closed by `entailer!` alone in this case; it needs an explicit `seg_split_to_seg` + `seg_merge_to_seg` rewrite plus a sublist computation, because the entailer has no auto rule for splitting a single-element prefix out of a `seg` segment in this scope.

## Reference examples consulted

- `QCP_examples/CAV/verify_20260618_16072324621_p026_remove_duplicates/` and its proofs — used as the `contains` invariant/return blueprint.
- `QCP_examples/CAV/verify_20260618_16022725145_p025_factorize/` — auxiliary pattern for `IntArray::seg` / `IntArray::undef_seg` book-keeping in build-then-return functions.
- `QCP_examples/QCP_demos_LLM/int_array.strategies` and `SeparationLogic/SeparationLogic/ArrayLibCore.v` — confirmed that full↔seg conversion has no automatic strategy and must be done via `which implies` / `full_to_seg` / `seg_to_full`.

## Resolution

All four target `.v` files (goal, proof_auto, proof_manual, goal_check) compile from a fresh `symexec` run with no `Admitted` / `Axiom` / `admit` left in `proof_manual.v`. The QCP final-check sequence (deps -> goal -> proof_auto -> proof_manual -> goal_check) succeeds.
