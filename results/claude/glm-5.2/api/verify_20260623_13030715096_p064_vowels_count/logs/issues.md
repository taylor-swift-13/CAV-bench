# Verification issues for p064_vowels_count

## Annotation
- Added loop invariant tracking `count == count_regular_vowels_upto(i, l)` for the
  main loop. The post-loop `if` (last char is 'y'/'Y') and the `Ensure` clause
  `problem_64_spec` together produce four `return_wit` branches, which match the
  case analysis in `last_y_add`.

## proof_manual lemmas
The runner staged 28 manual obligations (12 safety + 12 entail + 4 return).
I added the following helper lemmas before the obligation proofs:

- `firstn_S_split`: `firstn (S n) l = firstn n l ++ [nth n l 0]` for `n < length l`.
- `count_app_single`: distributes `count_regular_vowels_list` over append-singleton.
- `count_upto_0`: base case `count_regular_vowels_upto 0 l = 0`.
- `count_upto_step`: inductive step for index `i+1` when `0 <= i < Zlength l`.
- `count_upto_full`: `count_regular_vowels_upto (Zlength l) l = count_regular_vowels_list l`.
- `count_upto_bound`: `0 <= count_regular_vowels_upto i l <= i`, used to discharge
  the `count + 1 <= INT_MAX` safety obligations.
- `Znth_app_l`: bridge to `app_Znth1` for indices strictly inside the original list.
- `is_regular_vowel_neg`: simplifies `is_regular_vowel x` to `false` when every
  candidate equality is negated (used in `entail_wit_2_11`).
- `return_helper_y` / `return_helper_other`: discharge `problem_64_spec l (count+1)`
  vs. `problem_64_spec l count` by case on the last character.

## Sticky points / fixes
- `INT_MAX` / `INT_MIN` are `Notation`s for `2147483647` / `-2147483648`, so we
  cannot `unfold` them; the bound proofs use plain `lia` together with
  `count_upto_bound`.
- After `pre_process; entailer!`, hypothesis names depend on `entailer!`s pure
  export; I use `match goal with` patterns instead of fixed names where helpful
  (for example aligning `Zlength l` with `len` via `rewrite <- H4`).
- `entail_wit_1` simplifies fully via `pre_process; subst; entailer!.` because
  `count_regular_vowels_upto 0 l` reduces by `simpl` to `0`.
- The `0` literal at the end of the C string appears as `0 :: nil` (not `[0]`)
  after `pre_process`, so the ltac patterns avoid `[_]` notation.

## Compile order verified
deps/string_bridge.v -> deps/p064_vowels_count.v -> p064_vowels_count_goal.v
-> p064_vowels_count_proof_auto.v -> p064_vowels_count_proof_manual.v
-> p064_vowels_count_goal_check.v
All steps compile cleanly with no `Admitted` remaining in `proof_manual.v`.
