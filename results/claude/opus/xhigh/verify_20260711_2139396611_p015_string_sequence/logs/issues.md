# issues.md — verify_20260711_2139396611_p015_string_sequence

Case: `p015_string_sequence(int n)` builds the space-delimited decimal string
`"0 1 2 ... n"` into a freshly malloc'd char buffer. Spec (deps, read-only):
`problem_15_spec(n, out) := out = sequence_output n = sequence_prefix (n+1)`,
where `sequence_prefix_nat` appends `32 :: base_digits i 10` per value `i`,
and `base_digits`/`base_digits_pos`/`base_count_state`/`base_fill_full_state`
describe base-10 digit extraction. This is a 4-loop verification (outer `for i`,
digit-count `while`, zeroing `for j`, fill `while`).

Reference examples read (annotation / proof style, CharArray idioms):
- `QCP_examples/QCP_demos_LLM/chars.c`, `test_write.c`, `test_write2/3/11/33.c`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/char_array_strategy_proof.v`
  (CharArray.full_split_to_missing_i / missing_i_merge_to_full / full_empty /
   undef_seg lemmas, `store_array` structure)

## Issues encountered and resolutions

1. symexec: `cannot find the program variable t(357) in assertion` at the outer
   `for` body (`t = i;`). Cause: a loop `Inv Assert` must mention every in-scope
   local so QCP keeps its store. The scratch locals `t/digits/j/fill` were not
   referenced in the outer invariant. Fix: bind them existentially
   (`exists tv dgv jv flv, t == tv && ...`) in each invariant that does not
   already constrain them (count loop adds `j/fill`, zeroing adds `t/fill`,
   fill adds `j`).

2. symexec: `Assign Exec fail` on `out[k] = 32` and `out[k+j] = 0`. Cause: the
   array-write strategy needs the index-in-bounds fact (`k < cap`, `k+j < cap`)
   as a *directly available* linear pure fact; it cannot derive it from the
   opaque length/monotonicity lemmas. Fix: carry explicit bounds in the
   invariants: `0 <= k && k < cap` (main/count), `k + Zlength(base_digits(i,10)) + 1 <= cap`
   (count), `0 <= k && k + digits <= cap` (zeroing/fill).

3. symexec: `Assign Exec fail` on the fill-loop overwrite `out[k+fill] = 48+t%10`.
   Cause: needs `0 <= fill < digits` after `fill = fill - 1`, but `fill >= 1`
   (when `t > 0`) only follows by unfolding `base_fill_full_state`, which the
   strategy cannot do. Fix: inject an `/*@ Assert */` right after `fill = fill-1`
   that materializes `0 <= fill && fill < digits` and `t > 0`; its VC
   (`entail_wit_7`) is discharged in Coq by unfolding the predicate and using
   `base_digits` nonemptiness.

4. proof `safety_wit_19` (`digits + 1 <= INT_MAX`): needs `cap < INT_MAX`, which
   the Require guarantees (`12*(n+1)+1 < INT_MAX`) but the invariants had dropped.
   Fix: add `cap < INT_MAX` to all four invariants + the Assert; re-ran symexec.

5. Coq detail: `INT_MAX` is a Notation for the literal `2147483647` (no
   `unfold INT_MAX`); `lia` sees the literal directly. `÷` = `Z.quot`, `%` =
   `Z.rem`; for `t >= 0` converted to `Z.div`/`Z.modulo` via
   `Zquot.Zquot_Zdiv_pos` / `Zquot.Zrem_Zmod_pos` to line up with `base_digits`
   (which recurses with `n / base`, `n mod base`). `signed_last_nbits x 8 = x`
   for `0 <= x < 128` (digit chars 48..57).

6. Coq detail: `string_scope` (from the generated header) shadows `<=?`/`<?`;
   disambiguated the boolean case-splits in the `base_digits` lemmas with `%Z` /
   explicit `Z.leb`. `functional induction (base_digits n 10)` gives 4 cases
   (case hyps `e`,`e0`). `Znth n l a = nth (Z.to_nat n) l a`; proved a local
   `Znth_In_lem` via `nth_In` for the all-nonzero return obligation.

## Manual proof structure (proof_manual.v)

23 fully-proved helper lemmas about `base_digits`/`base_digits_pos`
(nonempty, `bdp_zero`, `bdp_pos`, content/length step `bdp_step`/`bdp_len_step`,
`base_digits_ge48`/`_nonzero`), `sequence_prefix` (`seqp_step`,
`seqp_len_step`, length monotonicity, all-nonzero), `repeat_Z`
(`Zlength_repeat_Z`, `repeat_Z_snoc`), `replace_Znth_repeat_fill` /
`replace_Znth_prefix_fill`, `signed_last_nbits_id`, `CharArray_full_one`,
`Znth_In_lem`. All 12 witness obligations (`safety_wit_19/34`,
`entail_wit_1..9`, `return_wit_1`) discharged with `Qed`; no `Admitted`,
no `Axiom`, no placeholder.

Contract (`Require`/`Ensure`) and the executable C body were preserved; only
verification annotations (`Inv Assert`, one `Assert`, `cap < INT_MAX`, local
existential bindings) were added.
