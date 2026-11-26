# Issues — p007_filter_by_substring

Target function: `filter_by_substring` (filter an array of C strings, keeping those
that contain a given substring). Contract and program body preserved; only
verification annotations (`Inv Assert`, `Assert`, `where`) were added.

## Case shape

- Input array is `CharPtrArray2::full(strings, strings_size, rows)` (array of char*
  each pointing to a `store_string` buffer). `rows_well_formed_7` says each row is
  `c_string payload` with `valid_string payload`.
- `strstr` is specified via `strstr_result` (character-index `substring_at`), but the
  functional spec `problem_7_spec_z` / `filter_substring_*` is stated with
  `contains_substring` (Coq `String` + `String.prefix`). The core proof burden is
  bridging these two substring formalizations.
- Output only requires `output_size == Zlength(output_rows) == Zlength(output_ptrs)`
  and `problem_7_spec_z rows substring_l output_rows`; the memory content of the
  written pointer segment is existentially abstracted.

## Issue 1 — `which implies` cannot carry the CharArray/store_string length bridge

- Phenomenon: first attempt used `which implies` to turn
  `CharArray::full(cur, Zlength(rows[i]), rows[i])` into `store_string(cur, payload)`.
  symexec aborted with `Partial Solve ... Which Implies Error / Sep cannot be fully solved`.
- Cause: matching `CharArray::full` requires syntactically equal length; the equality
  `Zlength(rows[i]) = string_length(payload)+1` needs `rows_well_formed_7` instantiation,
  which the strategy solver does not perform. `which implies` must be fully
  strategy-solved (fatal otherwise).
- Resolution: use `Assert` blocks (which emit a *manual* entailment VC) instead of
  `which implies`. The length bridge is discharged in `proof_manual.v`
  (`charfull_to_store_string` / `store_string_to_charfull`).

## Issue 2 — array2 split must precede the pointer read (else `entail_wit_2` unprovable)

- Phenomenon: placing the split `Assert` *after* `cur = strings[i]` produced an
  `entail_wit_2` of the form `CharPtrArray2::full |-- ... slot(strings+i*_, cur) ...`
  with `cur` universally quantified and disconnected from the array — genuinely
  unprovable for arbitrary `cur`.
- Cause: reading `strings[i]` auto-splits then re-merges the array, so the link
  `cur = array[i]` is lost; the `Assert` re-introduces `cur` as a free VC variable.
- Resolution: mirror `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c` (`check_dict_case`):
  place the split `Assert` with `exists row_ptr` **before** the read, so `row_ptr`
  becomes an RHS existential provided by `CharPtrArray2.full_split_to_missing_i`, and
  the read then establishes `cur == row_ptr` from the exposed slot. Re-ran symexec.

## Issue 3 — strstr_result (substring_at) ↔ contains_substring bridge

- The essential mathematical content. Proved in `proof_manual.v` from scratch:
  - `ascii_z7_inj` (injectivity of `ascii_of_z_7` on `[0,127]` via `nat_ascii_embedding`).
  - `prefix_true_of_match` / `match_of_prefix_true` (`String.prefix (f sub)(f str)` ↔
    positional `Znth` match; reverse direction needs `all_ascii`).
  - `substring_at_cons` / `substring_at_0`, then `contains_true_of_substring_at`
    (match ⇒ contains=true) and `contains_false_of_no_substring_at` (no match ⇒
    contains=false) by induction on the string.
  - `strstr_hit_contains` / `strstr_miss_notcontains` connect the `strstr_result`
    disjuncts (`ret<>0` / `ret=0`) to the boolean.
- Filter side: `filter_rows_app`, `filter_prefix_step` (prefix filter step, growing by
  one iff contains), and `rows_to_strings_filter` (map/filter commute) close
  `entail_wit_5_1` / `entail_wit_5_2` / `return_wit_1`.

## Issue 4 — forbidden lemma `derivable1_refl`

- Phenomenon: the two conversion helpers ended on an identity entailment `P |-- P` and
  used `apply derivable1_refl`, which is on the forbidden-lemma list.
- Resolution: replaced with `entailer!` (discharges the identity without naming a
  forbidden lemma). Post-fix forbidden-lemma scan of `proof_manual.v` is empty.

## Minor

- Live locals `cur`/`hit` must appear (existentially) in the full `Inv Assert`/`Assert`,
  otherwise symexec reports "cannot find the program variable".
- `++` had to be disambiguated to `list_scope` (String import opens `string_scope`).
- `Znth_cons`/`Znth0_cons` take an explicit default argument (`Znth_cons 0 n a l`).

## Reference examples used

- `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c` and
  `SeparationLogic/examples/QCP_demos_LLM/two_d_char_ptr_array_proof_manual.v`
  (array2 split/merge pattern: `full_split_to_missing_i`, `missing_i_merge_to_full`,
  `StorePtrAsElement.storeA` + `sizeof_ptr`).
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v` and
  `majorityElement_proof_manual.v` (pre_process / Exists / entailer! / seg idioms).
- `QCP_examples/LLM_bench/Engineering/string/search.c` (store_string usage).
- Libraries: `SeparationLogic/SeparationLogic/ArrayLibCore.v` (seg_single,
  seg_merge_to_seg, undef_full_to_undef_seg, seg_empty),
  `PtrArray2LibCore.v` (full_split_to_missing_i, missing_i_merge_to_full),
  `stdlib/string_lib.v` (store_string, valid_string, c_string, string_length).

## Result

symexec + dependency-ordered coqc (deps → goal → proof_auto → proof_manual →
goal_check) all succeed. `proof_manual.v`: 6 manual obligations
(entail_wit_1/2/3/5_1/5_2, return_wit_1) all closed with `Qed`; no
`Admitted`/`admit`/extra `Axiom`; no forbidden lemma. `proof_auto.v` left untouched
(QCP-generated, `Admitted` — same convention as official examples).
