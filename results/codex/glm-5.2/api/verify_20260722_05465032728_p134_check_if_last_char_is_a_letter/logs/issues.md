# Issues Log — p134_check_if_last_char_is_a_letter

## Case Summary

Direct proof of `p134_check_if_last_char_is_a_letter`: checks whether the last
character of a C string is an alphabetical character and is not part of a word
(single letter or preceded by a space). The function returns 1 (true) or 0 (false).

The staged annotation and spec (`deps/p134_check_if_last_char_is_a_letter.v`)
were already correct and required no modification:
- `is_alpha`, `ascii_range`, `ends_with_single_letter`, `problem_134_spec`
  are mathematical property definitions (not algorithm mirrors).
- The C annotation uses `CharArray::full` for the string buffer and
  `problem_134_spec` for the functional spec.

## Symexec

Symexec succeeded on the first run with the staged annotation. No annotation
changes were needed. 10 manual return-witness VCs were generated.

## Manual VC Proofs (10 witnesses)

All 10 return witnesses in `proof_manual.v` were discharged with real proofs.

Key proof technique: each witness has `retval = len = Zlength(l)`. The
precondition states bounds on `Znth (retval-1) (l ++ [0]) 0` (and
`Znth (retval-2) (l ++ [0]) 0` for some). Using `app_Znth1` from
`ListLib.General.Length` to convert `Znth i (l ++ [0]) 0` to `Znth i l 0`
(for `0 <= i < Zlength l`), then substituting `retval = Zlength l`, the
precondition facts are connected to the `ends_with_single_letter` /
`is_alpha` definitions in the postcondition `problem_134_spec`.

Witness grouping:
- **Returns 0 (negate ends_with_single_letter)**:
  - wit_10: `len = 0` → `1 <= Zlength l` fails.
  - wit_9: last char `< 65` → `is_alpha` fails (both branches).
  - wit_8: `90 < last < 97` → `is_alpha` fails (both branches).
  - wit_7: last char `> 122` → `is_alpha` fails (both branches).
  - wit_1: last char alpha, `txt[n-2] <> 32`, `len >= 2` → disjunction fails.
  - wit_2: same as wit_1 (lowercase branch).
- **Returns 1 (prove ends_with_single_letter)**:
  - wit_5: `retval = 1`, `65 <= last <= 90` → `Zlength l = 1`, alpha, `len = 1`.
  - wit_6: `retval = 1`, `97 <= last <= 122` → same structure.
  - wit_3: last alpha, `txt[n-2] = 32`, `len >= 2` → alpha + space disjunct.
  - wit_4: same as wit_3 (lowercase branch).

## Issues Encountered

1. `intro _.` caused a syntax error in this Coq setup; replaced with
   `intro Hx.` (named introduction).
2. Shell variable expansion of the `-Q <dir> ''` load-path argument mangled
   the empty string; resolved by running `coqc` commands directly.

## Reference Examples Consulted

- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v` — entailment
  proof pattern with `pre_process`, `split_pure_spatial`, `cancel`,
  `split_pures`, `dump_pre_spatial`.
- `SeparationLogic/listlib/General/Length.v` — `app_Znth1`, `Zlength_app`,
  `Zlength_nonneg` lemmas for Znth/app reasoning.

## Final Status

- No `Admitted` or extra `Axiom` in `proof_manual.v` or deps lib.
- `proof_manual.v` contains only 10 witness theorem proofs (no helper lemmas
  or top-level definitions).
- Full QCP final-check sequence (deps → goal → proof_auto → proof_manual →
  goal_check) compiles with exit code 0.
- Temporary `.aux` and `.tmp` test files cleaned up.

Final Result: Success
