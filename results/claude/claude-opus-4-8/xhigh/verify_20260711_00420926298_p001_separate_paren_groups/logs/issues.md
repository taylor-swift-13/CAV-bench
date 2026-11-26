# Issues — verify_20260711_00420926298_p001_separate_paren_groups

Target function: `separate_paren_groups` (HumanEval p001 — split top-level parenthesis groups).
Phase reached: annotation already staged; work was **proof-only** on `*_proof_manual.v`
(14 manual `entail_wit` obligations, all left as `Proof. Admitted.` by symexec).

The staged `deps/p001_separate_paren_groups.v` already provides the full mathematical
spec (`paren_scan_state_1`, `paren_output_rows_1`, `paren_safe_input_1`, `problem_1_spec_z`)
and the loop-step lemmas (`paren_scan_state_1_step_open_start/open_continue/close_finish/
close_continue/space`, `paren_scan_state_1_initial/change_level/nonzero_start/level0_start`,
`paren_payload_1_step(_offset_c_string)`, `paren_row_1_unfold`, `Zlength_paren_payload_1`,
`paren_rows_heap_1_nil/app_single`, `valid_paren_input_1_space`). The manual proofs connect
the symexec-generated separation-logic VCs to those lemmas.

## Reference material actually read
- Array/string builtin predicates + lemmas: `SeparationLogic/SeparationLogic/ArrayLibCore.v`
  (`full_empty`, `seg_empty`, `undef_seg_empty`, `undef_full_to_undef_seg`,
  `undef_full_split_to_undef_missing_i`, `seg_empty`), `SeparationLogic/ArrayLib.v`
  (`CharArray`/`PtrArray` are `ArrayLib` functor instances).
- `store_string` definition: `SeparationLogic/stdlib/string_lib.v`
  (`store_string p s = CharArray.full p (string_length s + 1) (c_string s)`), so it is
  unfolded to expose the underlying `CharArray.full`.
- Tactic vocabulary: `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`.

## Issue 1 — `Exists` failed with "expected string" in entail_wit_6
- Symptom: `Exists (output_ptrs_2 ++ (row :: nil)) ...` -> `Error: The term "output_ptrs_2"
  has type "list Z" while it is expected to have type "string"`.
- Cause: `Local Open Scope string_scope` is open, so `++` parsed as `String.append`, making
  the tactic argument ill-typed (expected `string`).
- Fix: use explicit `app`/`cons` in the `Exists` argument
  (`Exists (app output_ptrs_2 (cons row nil)) (app output_rows_2 (cons (paren_row_1 ...) nil))`).

## Issue 2 — `c_string` name collision in entail_wit_6 premise
- Symptom: after `apply paren_scan_state_1_step_close_finish`, the `Znth i (c_string s) 0 = 41`
  premise printed as `Znth i (naive_C_Rules.c_string str_l) 0 = 41`, while the annotation-sourced
  `PreH14 : ch = Znth i (c_string str_l) 0` uses the currently-in-scope `c_string`. Direct
  `rewrite <- PreH14` reported "Found no subterm matching".
- Fix: `rewrite PreH14 in PreH13; exact PreH13.` — `exact` closes it up to conversion
  (both `c_string` definitions are `s ++ [0]`, hence convertible).

## Issue 3 — `lia` could not close bounds in entail_wit_10
- Symptom: after `entailer!`, 4 residual arithmetic goals over `Zlength (paren_output_rows_1 str_l)`
  (`out_size = ...`, `... <= string_length + 1`, `... < INT_MAX`, `Zlength output_ptrs_2 = ...`).
  `lia` treated `Zlength (paren_output_rows_1 str_l)` and `Zlength output_rows_2` as unrelated.
- Fix: `rewrite Hrows_eq in PreH9` (using `output_rows_2 = paren_output_rows_1 str_l` derived
  from the loop-end `paren_scan_state_1`), then `all: unfold string_length in *; lia`.

## Verification of C<->goal correspondence
- Re-ran symexec into scratch files and diffed: regenerated `_goal.v` is byte-identical to the
  staged `_goal.v`, confirming the annotated C still matches the generated VCs. `proof_manual.v`
  was NOT regenerated (annotation unchanged; proof-only change).

## Final-check result
- Dependency-ordered coqc from a clean state all pass:
  deps -> goal -> proof_auto -> proof_manual -> goal_check (all OK).
- `proof_manual.v`: no `Admitted` / extra `Axiom` / `admit` / `Abort`; 14 `Qed`.
- Forbidden-lemma scan (verification-orchestrator/docs/forbidden_lemma.md): no hits.
- `goal_check.v` builds the `VC_Correctness : VC_Correct` module including proof_auto +
  proof_manual, so all obligations are genuinely discharged.
