# Issues Log — p136_largest_smallest_integers

## Case
- Input C: `p136_largest_smallest_integers.c` (find largest negative & smallest positive integer in array)
- Workspace: `verify_20260720_23560315585_p136_largest_smallest_integers`
- Mode: direct proof (annotation + symexec + manual proof)

## Annotation design
The C program iterates an array tracking `maxneg` (largest negative, or 0) and `minpos`
(smallest positive, or 0). The staged spec (deps) defines `largest_smallest_prefix`
using `largest_negative_state`/`smallest_positive_state` over `sublist 0 i input_l`.

Added one loop invariant before the `for`:
```
exists l1 l2,
  lst == lst@pre && lst_size == lst_size@pre &&
  input_l == app(l1, l2) && i == Zlength(l1) &&
  0 <= i && i <= lst_size && lst_size == Zlength(input_l) &&
  largest_smallest_prefix(i, input_l, maxneg, minpos) &&
  IntArray::full(lst, lst_size, input_l)
```
The `l1/l2` prefix split is the standard QCP idiom (cf. `majorityElement.c`) that lets
the step witnesses relate `lst[i]` to the head of `l2` and `sublist 0 i input_l` to `l1`.

symexec generated 9 manual obligations: 1 init, 7 step (2 independent `if`s × branch
conditions), 1 return.

## Issues encountered & resolution

1. **`[]` notation conflict with SetsClass.** Lemma statements using `[]` triggered
   `Could not find an instance for "Sets.SETS (list A)"`. Fixed by using `nil` and
   `h :: nil` instead of `[]` and `[h]` throughout the helper lemmas.

2. **Wrong `Z2Nat` lemma.** Initially used `Z2Nat.inj` (an injectivity lemma) instead
   of `Nat2Z.id : Z.to_nat (Z.of_nat n) = n`. Fixed by proving a helper
   `Z_to_nat_Zlength` and using `Nat2Z.id`.

3. **`nat` vs `Z` scope for `-`.** With `Local Open Scope Z_scope`, expressions like
   `length l1 - length l1` were parsed as `Z` subtraction. Fixed by adding `%nat`
   annotations: `(length l1 - length l1)%nat`.

4. **`/\` right-associativity.** `destruct H as [A B C]` on `A /\ B /\ C` failed
   because `/\` is right-associative (2 top-level conjuncts). Fixed with nested
   patterns `[A [B C]]`.

5. **`lia` cannot close conjunctions.** `0 <= 0 <= Zlength l` is `0 <= 0 /\ 0 <= Zlength l`;
   `lia` cannot close a conjunction directly. Fixed by using `repeat split; try lia`
   to split all conjunctions and close the arithmetic ones.

6. **Missing `dump_pre_spatial`.** Pure subgoals after `split_pures` need
   `dump_pre_spatial.` first to unwrap QCP `“…”` notation before `rewrite`/`lia`/`exact`.
   Added to every `split_pures` subgoal (following `majorityElement_proof_manual.v`).

7. **Return witness spatial goal: cells vs `IntArray.full`.** The LHS had two raw
   cells `(retval_2 + k*INT) |-> v`; the RHS had `IntArray.full retval_2 2 [maxneg; minpos]`.
   `cancel`/`entailer!` alone could not match them (array strategies work LHS→RHS for
   `full` decomposition, not the reverse). Fixed by:
   - `seg_single` to convert each cell to a 1-element `seg`;
   - `replace (0+1) with 1` / `replace (1+1) with 2` to normalize `lo+1` terms;
   - `seg_merge_to_seg … ; try lia` to merge the two segs (the `try lia` discharges
     the `0 <= 1 <= 2` side condition);
   - `seg_to_full` to convert the merged seg to `full`;
   - `replace` to normalize `retval_2 + 0*INT` → `retval_2` and `2-0` → `2`;
   - `cancel (IntArray.full …)`.

8. **`seg_merge_to_seg` side condition.** `sep_apply` left the `0 <= 1 <= 2` pure side
   condition open. Fixed with `; try lia`.

9. **`Zlength_cons` not found.** `rewrite Zlength_cons` did not match. Replaced with
   `rewrite Zlength_correct; simpl; reflexivity` for `2 = Zlength [maxneg; minpos]`.

10. **Lemma name typo.** `p136_largest_smallest_integers_entail_wit_4` → fixed to
    `…_entail_wit_2_4`.

11. **`sps_extend_update_lt` argument order (wit_2_2).** Initially passed proofs in
    wrong order (`H0 H H1` instead of `H1 H0 H`). Fixed to match the lemma signature
    `(x > 0, minpos <> 0, x < minpos)`.

## Final state
- `proof_manual.v`: all 9 witnesses genuinely discharged; helper lemmas (sublist/Znth
  identities, `largest_negative_state`/`smallest_positive_state` extension lemmas,
  state→option-spec conversion lemmas) are proven with no `Admitted`/`Axiom`.
- Full coqc sequence (deps → goal → proof_auto → proof_manual → goal_check) compiles.
- No `Admitted`/extra `Axiom` in `proof_manual.v`.
