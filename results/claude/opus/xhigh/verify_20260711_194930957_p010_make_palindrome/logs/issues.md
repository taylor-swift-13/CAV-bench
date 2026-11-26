# Issues — p010_make_palindrome

Case: `p010_make_palindrome` (shortest palindrome beginning with a supplied string).
Target function: `p010_make_palindrome`. Proof style: direct proof, predicate-first annotation.
Contract (function-level Require/Ensure) preserved unchanged; only verification annotation
(loop invariants / Assert) and `proof_manual.v` were authored.

## Reference examples read (in-scope only)
- `QCP_examples/QCP_demos_LLM/test_write.c`, `test_write2..15.c`, `chars.c` — CharArray partial-write
  invariant pattern `CharArray::full(p,k,content) * CharArray::undef_seg(p,k,n)`, and the char-array
  strategy rules in `QCP_examples/QCP_demos_LLM/char_array.strategies`.
- `QCP_examples/LLM_bench/Engineering/string/strlen.c` — char-array loop-over-string invariant shape.
- `SeparationLogic/examples/QCP_demos_LLM/chars_goal.v`, `chars_proof_manual.v` — generated file
  structure and the `pre_process / split_pure_spatial / cancel / split_pures / dump_pre_spatial`
  entailment idiom; `CharArray.full_empty`, `CharArray.undef_full_to_undef_seg`,
  `CharArray.undef_seg_empty`.
- `SeparationLogic/examples/QCP_demos_LLM/swap_proof_manual.v` — `Left`/`Right`/`Exists` idiom for
  disjunction/existential goals; `apply derivable1_refl` to finish identical entailments.
- `SeparationLogic/examples/QCP_demos_LLM/int_array_merge_rel_proof_manual.v` — `÷` (`Z.quot`) bound
  handling (`Z.quot_lt_upper_bound` etc.); here `INT_MAX ÷ 2` is a closed literal, closed by
  `assert (INT_MAX ÷ 2 = 1073741823) by reflexivity; lia`.

## Issues encountered and resolutions

1. **Full-assertion drops live locals (`cannot find the program variable i`).**
   The middle `Assert` after `if (best == n) best = 0;` and loop-3 `Inv Assert` omitted the still-live
   local `i`; QCP full assertions must account for every live local. Symptom first as
   `cannot find the program variable i(406)` then `Fail to Remove Memory Permission of i`.
   Fix: added `0 <= i && i <= n` to the middle `Assert` and to loop-3 invariant to keep `i` live.

2. **symexec skips an existing (empty) `proof_manual.v`.**
   A 0-byte `proof_manual.v` left by an early failed run caused
   `Warning: manual proof file not updated. file open failed or file already exists.`
   Fix: deleted the empty file and reran symexec to obtain the manual template with `Admitted` holes.

3. **`string_bridge` shadows stdlib `list_ascii_of_string`.**
   `deps/string_bridge.v` defines its own `list_ascii_of_string` (identical body but a distinct
   constant), and `palindrome`/`problem_10_spec` use it, so stdlib lemmas
   (`string_of_list_ascii_of_string`, `list_ascii_of_string_of_list_ascii`) do not apply directly.
   Fix: proved own bridge lemmas (`sola_las`, `las_sola`, `las_string_of_list`, `las_app`,
   `string_of_list_app`, `palindrome_iff`) by induction against the `string_bridge` definitions.

4. **`ascii_of` non-injectivity in general → minimality needs the byte range.**
   Recovering `l[i] = l[j]` from equal output chars requires `ascii_of` injective on `[0,256)`.
   Fix: `ascii_of_inj` via `Ascii.nat_ascii_embedding` and `ascii_range l` (given in the contract).

5. **`prefix` is `{struct s2}` — `simpl` will not reduce `prefix "" t` for variable `t`.**
   Fix: `prefix_append` / `prefix_app_exists` reduced by `destruct t` / `simpl in H` instead of `simpl`.

6. **QCP entailment pure goals stay in `spatial |-- "prop"` form.**
   After `split_pures` the pure conjuncts are still entailments; `assumption`/`lia` do not apply until
   `dump_pre_spatial` strips the spatial hypothesis. Fix: `split_pures; dump_pre_spatial; (try assumption; try lia)`,
   and pre-`assert` the non-trivial RHS facts (loop-1 implications, `first_pal_suffix`, `pal_suffix`,
   the extended matched-pairs `forall`) so `assumption` closes them.

7. **`return_wit_1` bullet/`emp` fragility.**
   Rewriting `CharArray.undef_seg_empty` / `replace` on the size *inside* the spatial `-` bullet left a
   residual that broke bullet focus. Fix: do `undef_seg_empty` rewrite, `make_pal_output_sublist` rewrite,
   and the size `replace` *before* `split_pure_spatial`, then cancel the two `full`s in the spatial bullet.
   `&(var)` local-store leftovers (entail_wit_1) closed with `apply derivable1_refl`.

## Core proof
`return_wit_1` discharges `problem_10_spec l (make_pal_output best l)` via `problem_10_spec_holds`:
- prefix: `string_of_list_app` + `prefix_append`;
- palindrome: `make_pal_output_is_rev` (list-Z self-reverse from `pal_suffix_sym`) + `palindrome_iff`;
- minimality: any palindrome with `string_of_list l` prefix and length `< len+best` yields
  `pal_suffix (len'-len) l`, contradicting `first_pal_suffix`.
`is_pal_suffix` VCs use the matched-pairs loop invariant `forall p in [start,i), l[p]=l[start+n-1-p]`.

## Status
Final-check sequence (symexec → coqc deps → goal → proof_auto → proof_manual → goal_check) passes.
No `Admitted`, no extra `Axiom`, no `admit` in `proof_manual.v`.
