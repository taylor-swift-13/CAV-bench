# Issues Log — p159_eat (verify_20260722_09150818181_p159_eat)

## Case summary
- Target function: `p159_eat` (direct proof).
- Program: hungry-rabbit carrot counter returning a 2-element `IntArray`
  `[total_eaten_after, remaining_after]`. If `need > remaining`, eat all
  remaining (`[number+remaining, 0]`); otherwise eat `need`
  (`[number+need, remaining-need]`).
- Contract (function-level `Require`/`Ensure`) preserved unchanged; no
  annotation, loop invariant, or C implementation edits were made.
- Spec definitions `problem_159_pre` / `problem_159_spec` live in the
  read-only staged dep `deps/p159_eat.v`; they are correct mathematical
  properties (not algorithm mirrors) and were not modified.

## Symexec
- Ran the provided `symexec` command once; symbolic execution reached the end
  of `p159_eat` and generated `p159_eat_goal.v`, `p159_eat_proof_auto.v`,
  `p159_eat_proof_manual.v` successfully.
- No annotation changes were needed, so symexec was not re-run (re-running
  would overwrite the proved `proof_manual.v`). Generated files remain
  current w.r.t. the unchanged annotated C.

## Manual proof obligations (proof_manual.v)
Five witnesses, all discharged with real proofs (`Qed`, no `Admitted`/`Axiom`):

1. `safety_wit_6` — overflow safety of `number + remaining`
   (`need > remaining` branch). From `problem_159_pre` bounds
   (`0 <= number,remaining <= 1000`) ⇒ `0 <= number+remaining <= 2000`,
   within `INT_MIN..INT_MAX`. `pre_process; split_pures; dump_pre_spatial;
   unfold problem_159_pre; lia`.
2. `safety_wit_10` — overflow safety of `number + need`
   (`need <= remaining` branch). Same bound reasoning.
3. `safety_wit_12` — overflow safety of `remaining - need`
   (`need <= remaining` ⇒ `0 <= remaining-need <= 1000`).
4. `return_wit_1` — `need <= remaining` return path. Witness
   `output_l = [number+need; remaining-need]`, `output_size = 2`,
   `data = retval_2`. Spatial: reassemble the two int point-stores into
   `IntArray.full` via `seg_single` + `seg_merge_to_full` (normalising the
   `lo+1` indices and the `++` list with `replace`/`reflexivity`), then
   `cancel` the struct fields. Pure: discharge `problem_159_spec` left
   disjunct (`remaining >= need` by `lia`; list equality by `reflexivity`).
5. `return_wit_2` — `need > remaining` return path. Witness
   `output_l = [number+remaining; 0]`. Same array reassembly; pure side
   uses the right disjunct of `problem_159_spec` (`remaining < need` by
   `lia`).

## Key issue encountered & resolution
- Initial attempt to reassemble point-stores into `IntArray.full` via
  `seg_single` + `seg_merge_to_full` failed because `seg_single` produces
  `seg x lo (lo+1) [a]`, leaving unreduced `0+1` / `1+1` indices that did
  not syntactically match `seg_merge_to_full`'s expected `seg .. 1 ..` /
  `seg .. 2 ..`. Fixed by inserting `replace (0+1) with 1 by lia` and
  `replace (1+1) with 2 by lia` between the `seg_single` and
  `seg_merge_to_full` calls. An alternative `unfold IntArray.full; simpl`
  path over-reduced the store addresses and broke `cancel`, so the
  lemma-based reassembly was preferred.

## Final-check
- Dependency-ordered coqc compilation all succeeds:
  `deps/p159_eat.v` → `p159_eat_goal.v` → `p159_eat_proof_auto.v` →
  `p159_eat_proof_manual.v` → `p159_eat_goal_check.v`.
- `proof_manual.v`: no `Admitted`, no `Axiom` declaration, no helper
  lemmas / top-level `Definition`/`Fixpoint`/`Inductive`/`Notation`;
  contains only the 5 witness theorem proofs.
- `deps/p159_eat.v` (spec lib): no `Admitted`/`Axiom`.
- `proof_auto.v` left untouched (normal QCP-generated output).
