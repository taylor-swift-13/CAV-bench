# Issues Log

## Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!" at line 60.
- **Root cause**: The for loop had no `Inv Assert` annotation.
- **Fix**: Added `Inv Assert` with `largest_smallest_prefix(i, input_l, maxneg, minpos)` predicate from deps, plus `@pre` bridge and array resource.
- **File**: `QCP_examples/CAV/verify_20260626_04433524648_p136_largest_smallest_integers/verify_20260626_04433524648_p136_largest_smallest_integers.c`

## Issue 2: Misspelled tactic name `entiller!`
- **Symptom**: Syntax error at `entiller!` — "Unable to find an instance" / "Syntax error".
- **Root cause**: Tactic name is `entailer!` (with `a`), not `entiller!` (with `i`).
- **Fix**: Global replace `entiller!` → `entailer!`.

## Issue 3: `In` singleton destruct pattern
- **Symptom**: "Cannot find any non-recursive equality over x" when using `simpl in Hx. subst x. lia.`
- **Root cause**: After `simpl`, `Hx` becomes a disjunction `Znth i input_l 0 = x \/ False`, not a direct equality. `subst x` can't find an equality.
- **Fix**: Changed to `simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.` to first destruct the disjunction.

## Issue 4: `apply Hmp_min` / `apply Hmn_max` goal mismatch in update cases
- **Symptom**: "Unable to unify" when `apply Hmp_min` on goal `x > 0 -> Znth i input_l 0 <= x`.
- **Root cause**: In update cases (entail_wit_2_2, 2_4), the goal conclusion differs from the lemma conclusion (`Znth i input_l 0 <= x` vs `minpos <= x`). Need to bridge with comparison facts.
- **Fix**: Changed to `intros Hxpos. pose proof (Hmp_min x Hx Hxpos) as Hle. lia.` (and similarly for `Hmn_max`).

## Issue 5: `apply Hno_pos in Hx. lia.` / `apply Hno_neg in Hx. lia.` — `lia` can't handle negation
- **Symptom**: Potential issue with `lia` not understanding `~ (x > 0)`.
- **Fix**: Changed to explicit `intros Hxpos. apply Hno_pos in Hx. exfalso. apply Hx. exact Hxpos.` pattern.

## Issue 6: Return witness — `entiller!` leaves spatial goal for `IntArray.full` construction
- **Symptom**: After `Exists` and `entiller!`, a spatial goal remained: deriving `IntArray.full retval_2 2 (maxneg :: minpos :: nil)` from individual int cells.
- **Root cause**: `entiller!` couldn't automatically construct `IntArray.full` from individual `storeA` cells.
- **Fix**: Added `try (rewrite IntArray.full_unfold; rewrite IntArray.seg_unfold; rewrite IntArray.seg_empty; entailer!)` to manually decompose the `IntArray.full` into cells that `entailer!` can match.

## Issue 7: Return witness — `repeat split` over-splits `largest_smallest_prefix`
- **Symptom**: "Wrong bullet" errors because `repeat split` unfolded and split `largest_smallest_prefix` into arithmetic sub-goals.
- **Root cause**: `largest_smallest_prefix` is transparent and `repeat split` unfolds it, creating more goals than expected.
- **Fix**: Used explicit `split; [reflexivity |]. split.` instead of `repeat split`, and handled `largest_smallest_prefix` goal directly with `rewrite Hi in H7; exact H7`.

## Issue 8: Return witness — `let (a, b) := ...` not reducible by `split`
- **Symptom**: "Not an inductive goal with 1 constructor" when trying `split` on the `let` expression.
- **Root cause**: The `let (a, b) := (neg_option_of_value maxneg, pos_option_of_value minpos) in ...` is not a direct `/\` and `cbv beta iota` / `cbn` doesn't reduce it because `neg_option_of_value` is a function application (not a constructor).
- **Fix**: Used `assert` to prove `is_largest_negative` and `is_smallest_positive` separately, then combined with `exact (conj Hlarge Hsmall)` (definitional equality via iota reduction).

## Issue 9: Return witness — `is_largest_negative input_l None` is `forall`, not `/\`
- **Symptom**: "Not an inductive goal with 1 constructor" when `split` on `is_largest_negative input_l None`.
- **Root cause**: After `cbn`, `is_largest_negative input_l None` reduces to `forall x, In x input_l -> ~(x < 0)`, which is a `forall`, not a `/\`.
- **Fix**: Used `intros x Hx. apply Hno_neg. exact Hx.` for the `None` case instead of `split`.

## Issue 10: Return witness — `lia` can't use `Z.eqb` facts
- **Symptom**: "Cannot find witness" when `lia` tries to use `maxneg =? 0 = false`.
- **Root cause**: `lia` doesn't interpret `Z.eqb` results as equality/inequality constraints.
- **Fix**: Used `apply Z.eqb_eq in Heq` (for true case) and `apply Z.eqb_neq in Heq` (for false case) to convert `Z.eqb` facts to `=` / `<>` before using `lia`.

## Issue 11: `apply Hmn_max; exact Hx` — two premises not handled
- **Symptom**: Tactic failure when `apply Hmn_max; exact Hx` — `Hmn_max` has two premises (`In x l` and `x < 0`).
- **Root cause**: `;` applies `exact Hx` to ALL subgoals, but `Hx` only matches the first premise.
- **Fix**: Changed to `apply Hmn_max; assumption` which uses `assumption` to find matching hypotheses for each subgoal.
