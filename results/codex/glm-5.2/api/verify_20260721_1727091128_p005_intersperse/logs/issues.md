# Issues — p005_intersperse

## Case summary
- Target: `p005_intersperse` (direct proof). Writes input array `numbers`
  interspersed with `delimeter` into output buffer `out` of length
  `2*numbers_size - 1`.
- Contract (function-level `Require`/`Ensure`) preserved unchanged. The staged
  `Ensure` only requires the output buffer to be fully written with some list
  `outl` of length `2*numbers_size - 1` (it does not pin `outl` to
  `intersperse_list l delimeter`), so the proof obligation is purely the
  separation-logic resource/length fact.
- `deps/p005_intersperse.v` (read-only staged spec) defines `intersperse_list`
  as a mathematical `Fixpoint`; it is a legitimate math spec, not a C-loop
  mirror, and is not an algorithm mirror. No `common_case_formal_lib` exists
  for this case beyond this read-only dep.

## Annotation
- Added one `Inv Assert` before the `for` loop, predicate-first, tracking the
  written prefix with `IntArray::seg(out, 0, k, outl)` and the unwritten
  suffix with `IntArray::undef_seg(out, k, 2*numbers_size-1)`, plus the loop
  invariant `k == 2*i - 1`, `1 <= i <= numbers_size`, `@pre` bridges, range
  facts, and `Zlength(outl) == k`.
- Pattern follows `QCP_demos_LLM/array_cases.c` (`array_concat`, `memset`) and
  `sum.c`. No algorithm mirror; no extra `Assert` needed.

## Symexec
- `symexec` reached end of file on first run after annotation. Generated
  `goal`/`proof_auto`/`proof_manual` skeleton/`goal_check`. Re-running symexec
  later regenerated `goal`/`proof_auto`/`goal_check` byte-identical and left
  the filled `proof_manual.v` untouched ("manual proof file not updated ...
  already exists"), confirming generated files are current.

## Manual VC obligations (proof_manual.v)
Three witnesses, all discharged with `Qed` (no `Admitted`/`Axiom`):

1. `entail_wit_1` (loop entry, i=1, k=1): pre-state has a single store
   `out[0] = Znth 0 l 0` plus `undef_seg`. Witness `outl = [Znth 0 l 0]`,
   `sep_apply IntArray.seg_single` converts the store to a 1-element `seg`,
   then `cancel`.
2. `entail_wit_2` (loop step): the auto proof already merged the two
   per-iteration writes into one `seg out 0 ((k+1)+1) (outl_2 ++ [d] ++ [v])`.
   Witness `outl = outl_2 ++ [delimeter_pre] ++ [Znth i l 0]`; spatial cancels
   directly; pure goals are `lia` plus a `Zlength` rewrite.
3. `return_wit_1` (loop exit): `i = numbers_size` so `k = 2*numbers_size-1`;
   `undef_seg` collapses via `undef_seg_empty`, `seg` becomes `full` via
   `seg_to_full`; witness `outl = outl_2`.

## Issues hit and resolution
- **`cancel` syntactic mismatch (entail_wit_1):** symexec rule for writing
  index 0 of `undef_full` emits a literal `undef_seg out_pre 1 ...`, while the
  invariant instantiated at loop entry yields `undef_seg out_pre (0+1) ...`.
  `cancel` is syntactic, so it failed on `1` vs `0+1`. Fixed by
  `replace (0 + 1) with 1 by lia` before cancelling (avoids black-box
  `entailer!`).
- **`subst` grabbed wrong equation (return_wit_1):** `subst k` substituted
  using the precondition `k = 2*i - 1` instead of the desired
  `k = 2*numbers_size - 1`, leaving `i` free so `undef_seg_empty` could not
  match. Fixed by substituting `i` first (`assert (Hi : i = numbers_size_pre)
  by lia; subst i`) then `subst k`.

## Final check
- Dependency-ordered coqc from a clean build all pass:
  deps -> goal -> proof_auto -> proof_manual -> goal_check.
- `proof_manual.v`: 3 `Qed`, 0 `Admitted`, no `Axiom` declaration (the only
  `Axiom` text is the `Axioms` module import).
- `proof_auto.v` `Admitted` for safety/partial-solve wits is normal
  QCP-generated output (identical to reference `array_cases_proof_auto.v`); not
  edited.

Final Result: Success
