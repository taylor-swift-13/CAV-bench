# Issues — p159_eat

## Case
- Target function: `p159_eat` (hungry rabbit; allocate IntArray of size 2, fill `[total_eaten, remaining]`).
- Contract uses external predicates `problem_159_pre` / `problem_159_spec` (defined in `deps/p159_eat.v`).
- Spec is predicate-first: `problem_159_spec` is a mathematical disjunction
  (`remaining >= need` ⇒ `(number+need)::(remaining-need)::nil`;
   `remaining <  need` ⇒ `(number+remaining)::0::nil`), not an algorithm mirror.

## Annotation / symexec
- The staged annotated C already carried correct `Require`/`Ensure` using the
  external predicates; no annotation edits were needed.
- symexec ran cleanly on the staged C and produced 12 safety witnesses,
  2 return witnesses and 6 partial-solve witnesses.

## Manual proof obligations (proof_manual.v)
Five obligations were left as `Admitted` by symexec; all discharged with real proofs:

1. `safety_wit_6`  — `need > remaining` branch: prove `number+remaining` within
   `[INT_MIN, INT_MAX]`. From `problem_159_pre` (0<=number,remaining<=1000) via `lia`.
2. `safety_wit_10` — `need <= remaining` branch: `number+need` bounds, `lia`.
3. `safety_wit_12` — `need <= remaining` branch: `remaining-need` bounds, `lia`.
4. `return_wit_1`  — `need <= remaining` return: instantiate
   `output_l = (number+need)::(remaining-need)::nil`, `output_size=2`, `data=retval_2`;
   pure side discharged by `problem_159_spec` left disjunct; spatial side built by
   cancelling the struct fields and unfolding `IntArray.full`/`store_array`/
   `store_array_rec` so `entailer!` matches the two `Int |->` element stores.
5. `return_wit_2`  — `need > remaining` return: instantiate
   `output_l = (number+remaining)::0::nil`; right disjunct of `problem_159_spec`;
   same spatial pattern as `return_wit_1`.

## Key tactic notes
- `pre_process` already lifts precondition pure facts into the context, so the
  `problem_159_pre` hypothesis is located with `match goal with H : problem_159_pre ...
  |- _ => ...` rather than `Intros_p` (which fails with “no pure on the left (level 1)”).
- The pure inequality needed for the `problem_159_spec` left disjunct
  (`remaining >= need`) is the branch condition `need <= remaining`; `assumption`
  did not unify the `>=`/`<=` notational forms, so `lia` is used.
- `unfold IntArray.full, store_array, store_array_rec` followed by `entailer!`
  successfully reconstructs `IntArray.full p 2 [a;b]` from the two consecutive
  `# Int |->` stores (no manual `simpl` needed, avoiding arithmetic over-reduction
  of `0 * sizeof(INT)`).

## Result
- `proof_manual.v`: 0 `Admitted`, 5 `Qed`.
- Full final-check sequence (symexec → deps → goal → proof_auto → proof_manual → goal_check) passes via `run_audit.sh` (`[audit] SUCCESS`, exit 0).
- No `contract_program_mismatch_blocker`: Contract and program semantics agree.

Final Result: Success
