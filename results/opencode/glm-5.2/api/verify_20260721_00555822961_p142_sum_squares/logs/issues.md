# Issues Log — p142_sum_squares

## Case
- **Input C**: `p142_sum_squares.c` (function `p142_sum_squares`)
- **Proof type**: direct proof
- **Workspace**: `verify_20260721_00555822961_p142_sum_squares`

## Program summary
The function iterates over an integer array `lst` of size `lst_size`. For each index `i`:
- If `i % 3 == 0`: adds `lst[i] * lst[i]` to `sum`.
- Else if `i % 4 == 0`: adds `lst[i] * lst[i] * lst[i]` to `sum`.
- Else: adds `lst[i]` to `sum`.

Returns `sum`.

The Contract spec (`deps/p142_sum_squares.v`) defines:
- `transformed_value i x`: matches the C branch logic using `Z.rem i 3` and `Z.rem i 4`.
- `transformed_sum_from l start`: fold of `transformed_value` over list elements with incrementing index.
- `transformed_prefix_sum i l = transformed_sum_from (sublist 0 i l) 0`.
- `problem_142_spec l out := out = transformed_sum_from l 0`.
- `sum_squares_int_range l`: overflow-safety precondition ensuring all intermediate products and sums stay within `[INT_MIN, INT_MAX]`.

## Annotation
Added a single `Inv Assert` before the `for` loop:
```
lst == lst@pre && lst_size == lst_size@pre &&
0 <= lst_size && lst_size < INT_MAX &&
lst_size == Zlength(input_l) &&
0 <= i && i <= lst_size &&
sum == transformed_prefix_sum(i, input_l) &&
sum_squares_int_range(input_l) &&
IntArray::full(lst, lst_size, input_l)
```
The invariant tracks the prefix-sum relationship, preserves the overflow-safety precondition, and maintains the array resource. No changes to the function contract or C implementation.

## Issues encountered and resolved

### 1. `=?` notation conflict in `sac` scope
- **Symptom**: `assert (Hb : (Z.rem i 3 =? 0) = true)` failed with "The term `i % 3` has type `Z` while it is expected to have type `string`."
- **Cause**: With `Local Open Scope sac.` and `string_scope` active, `=?` is parsed as a string equality operator, not `Z.eqb`.
- **Fix**: Avoided `=?` notation in proof code. Used `rewrite H` (where `H : Z.rem i 3 = 0`) to simplify `transformed_value` by direct substitution, or used `destruct (Z.eqb (Z.rem i 3) 0) eqn:E` with `Z.eqb_eq` for the non-zero cases.

### 2. `Zlength` vs `Z.of_nat (length ...)` in helper lemma
- **Symptom**: `Nat2Z.inj_succ` failed to match after `simpl` over-reduced `Z.of_nat (S (length l1'))` to `Z.pos (Pos.of_succ_nat (length l1'))`.
- **Fix**: Proved `transformed_sum_from_app_n` by induction on a `nat` length parameter, then used `change` to convert the computed form back to `Z.of_nat (S ...)` before applying `Nat2Z.inj_succ`.

### 3. `firstn_all2` side condition in return witness
- **Symptom**: `rewrite firstn_all2 by lia` failed with "Cannot find witness" when using `IntArray.full_Zlength` (which gives `Zlength l = n`, leaving `Zlength` opaque to `lia`).
- **Fix**: Used `IntArray.full_length` instead, which gives `Z.of_nat (length l) = n`. After `rewrite <- Hlen` and `simpl`, `Z.to_nat (Z.of_nat (length l))` reduces to `length l`, making the `firstn_all2` side condition trivially provable by `lia`.

### 4. `entail_wit_1` solved by `pre_process` alone
- **Symptom**: `split_pure_spatial` after `pre_process` failed with "No such goal" — `pre_process` already discharged all obligations.
- **Fix**: Reduced to `pre_process. Qed.`

## Manual witnesses proved (11 total)
- **Safety** (6): `safety_wit_6` (sum+x², i%3==0), `safety_wit_7` (x², i%3==0), `safety_wit_11` (sum+x³, i%4==0), `safety_wit_12` (x³, i%4==0), `safety_wit_13` (x², i%4==0), `safety_wit_17` (sum+x, else)
- **Entailment** (4): `entail_wit_1` (init), `entail_wit_2_1` (preserve, i%3==0), `entail_wit_2_2` (preserve, i%4==0), `entail_wit_2_3` (preserve, else)
- **Return** (1): `return_wit_1` (final result)

## Helper lemmas added to proof_manual.v
- `transformed_sum_from_app_n` / `transformed_sum_from_app`: `transformed_sum_from` distributes over `++` with index offset.
- `transformed_value_mult3`, `transformed_value_mult4`, `transformed_value_id`: simplify `transformed_value` under each branch condition.

## Reference cases used
- `QCP_examples/QCP_demos_LLM/sum.c` + `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`: loop-sum invariant pattern, `sublist_split`/`sublist_single`/`sublist_length` usage, `firstn_all2` for return witness, `pre_process`/`split_pures`/`dump_pre_spatial`/`lia` tactic flow.

## Final status
- symexec: succeeded, generated files current.
- All 5 Coq files compile in dependency order: deps → goal → proof_auto → proof_manual → goal_check.
- `proof_manual.v`: no `Admitted`, no extra `Axiom`, no forbidden top-level `Definition`/`Fixpoint`/`Inductive`/`Notation`.
- Original C implementation and function contract unchanged.
