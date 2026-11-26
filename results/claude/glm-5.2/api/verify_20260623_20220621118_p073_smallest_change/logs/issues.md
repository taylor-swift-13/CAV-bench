# Issues — p073_smallest_change

## Case
Target function `p073_smallest_change`: counts the minimum number of element
changes needed to make an integer array palindromic, by iterating `i` while
`i < arr_size - 1 - i` and counting mismatches between `arr[i]` and
`arr[arr_size - 1 - i]`. Spec (read-only deps `p073_smallest_change.v`) defines
`problem_73_spec lv out := out = count_half_mismatches_upto (Zlength lv / 2) lv`
plus `smallest_change_int_range lv` for overflow safety.

## Initial state
- Annotated C had the function contract but NO loop invariant.
- symexec failed: `Lack of assertions in some paths for the loop!` (line 37).
- `proof_manual.v` was an empty pre-staged file (0 bytes) blocking regeneration.

## Annotation work (predicate-first)
Read reference examples `QCP_examples/QCP_demos_LLM/sum.c`,
`array_cases.c` and their proofs, plus
`.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`.

Added a single `Inv Assert` capturing the loop's hidden property:
- range/exec facts: `0 <= i`, `i + i <= arr_size`, `arr_size == Zlength(lv)`,
  `arr == arr@pre`, `arr_size == arr_size@pre`;
- carried hypothesis `smallest_change_int_range(lv)` for the `out += 1` overflow
  obligation;
- logical property: `out == count_half_mismatches_upto(i, lv)` (the count of
  mismatches already processed for indices `0..i-1`);
- spatial: `IntArray::full(arr, arr_size, lv)` (array never written).

Key bound choice `i + i <= arr_size`: at exit the condition
`i >= arr_size - 1 - i` together with `i + i <= arr_size` pins `i` to
`arr_size / 2` (the spec's index), requiring a parity argument in the return VC.

## Annotation syntax issues fixed
1. `2*i` in annotation parsed `*` as separation-logic star -> changed to `i + i`.
2. `count_half_mismatches_upto i lv` (Coq application) rejected by QCP parser ->
   changed to C-style `count_half_mismatches_upto(i, lv)`.
3. Removed the empty staged `proof_manual.v` so symexec regenerated the manual
   obligations.

## Manual proof obligations (5) in `proof_manual.v`
After symexec, `proof_manual.v` held 5 `Admitted` holes; all replaced by real
proofs (verified lemma names via `.tmp/` probes before writing):

- `safety_wit_9` — overflow of `out + 1` in the mismatch branch. Discharged by
  instantiating `smallest_change_int_range lv` at `i` (using
  `2*i < arr_size - 1 < Zlength lv` from the loop condition) and `lia`.
- `entail_wit_1` — loop invariant initialization. Closed by `pre_process` alone
  (QCP automation handles the trivial init: `out=0`, `count_half_mismatches_upto 0 lv = 0`).
- `entail_wit_2_1` — invariant step, mismatch branch. Proved the recurrence
  `count_half_mismatches_upto (i+1) lv = count_half_mismatches_upto i lv +
  (if Znth i lv 0 =? Znth (Zlength lv - 1 - i) lv 0 then 0 else 1)` via
  `Z2Nat.inj_add` / `Nat.add_1_r` / `cbn` / `Z2Nat.id`, then used the mismatch
  hypothesis (`Z.eqb ... = false`) to close with `lia`.
- `entail_wit_2_2` — invariant step, equal branch. Same recurrence; equal
  hypothesis makes the `if` reduce to `0`, `lia` closes.
- `return_wit_1` — exit. Proved `i = arr_size_pre / 2` from
  `arr_size - 1 <= 2*i <= arr_size` using `Z.div_add_l` + `Z.div_small` plus the
  fact `(2*i) mod 2 = 0` (via `Z.mod_mul`); then `out = count_half_mismatches_upto i lv`
  matches the unfolded `problem_73_spec`.

## Note on `lia` + `if`
`lia` does not reduce `if true/false then 0 else 1`, so each branch used an
explicit `replace (if <bool> then 0 else 1) with <n> by reflexivity` before
`lia`.

## Final state
- `run_audit.sh` reports `[audit] SUCCESS` (exit 0): source integrity, symexec,
  and the full dependency-ordered coqc chain (deps -> goal -> proof_auto ->
  proof_manual -> goal_check) all pass.
- `proof_manual.v` contains no `Admitted`/`Axiom`/helper-definition; every
  manual witness obligation is discharged by a real proof.
- Original executable C and function contract preserved (only an `Inv Assert`
  was added inside a `/*@ */` comment).
- `.tmp/` probe directory removed.

No `contract_program_mismatch_blocker`; the contract and program agree.
