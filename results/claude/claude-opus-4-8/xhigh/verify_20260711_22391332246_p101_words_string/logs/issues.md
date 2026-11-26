# issues.md — p101_words_string (CAV verify)

Target: `words_string` — split a C string into an array of word strings (HumanEval #101).
Proof style: predicate-first, direct separation-logic proof. The staged read-only deps
library `deps/p101_words_string.v` already provides the full mathematical spec
(`split_scan_state_101`, `word_payload_101`, `word_row_101`, `words_rows_heap_101`,
`words_output_rows_101`, `problem_101_spec_z`) together with every transition/step lemma,
so no `common_case_formal_lib` change was needed — only loop invariants + VC proofs.

Reference examples consulted (allowed dirs only):
- `QCP_examples/LLM_bench/Engineering/string/strcpy.c` + `strcpy_proof_manual.v`
  (undef_full -> full-prefix + undef_seg copy loop, terminating `\0`, entail/return idioms).
- `QCP_examples/QCP_demos_LLM/chars.c` + `chars_proof_manual.v`
  (`for`-loop char fill: `undef_full_to_undef_seg`, `full_empty`, append step).
- `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c` (array-of-pointers + nested-loop frame,
  `Inv Assert` / `Assert` / existential-in-invariant syntax).
- `QCP_examples/QCP_demos_LLM/majorityElement.c` (existential scan-state invariant on a
  `for` loop, `x == x@pre` bridges).
- `QCP_examples/LLM_bench/Algorithms/manacher/manacher.c` (all scratch locals listed in Inv).
- `SeparationLogic/SeparationLogic/ArrayLibCore.v` (`seg_empty`, `undef_seg_empty`,
  `full_empty`, `undef_full_to_undef_seg` statements — shared by `CharArray`/`PtrArray`).
- `SeparationLogic/stdlib/string_lib.v` (`string_length = Zlength`, `store_string`, `c_string`).

## Design (annotations)

Outer `for(i)` invariant keeps `split_scan_state_101 str_l i start rows` (the scan-state
predicate), `out_size == Zlength row_ptrs == Zlength rows`, the input `store_string`, the
output pointer array as written-prefix `PtrArray::seg(data,0,out_size,row_ptrs)` + unwritten
suffix `PtrArray::undef_seg(data,out_size,n+1)`, and the per-word heaps
`words_rows_heap_101(row_ptrs, rows)`. Inner copy loops maintain
`CharArray::full(w,k,word_payload_101(str_l,start,start+k)) * CharArray::undef_seg(w,k,len+1)`.
The final block after the loop handles a trailing in-progress word.

## Issues encountered and resolutions

1. **`cannot find the program variable ch(...) in assertion` (symexec, C:105).**
   A full `Inv Assert` fully re-specifies the symbolic state, so local temps modified in the
   loop (`ch`, `len`, `w`) were dropped and the assignment `ch = s[i]` could not find `ch`
   (confirmed against manacher.c, which lists every scratch local). Fix: bind them via fresh
   existentials in each invariant (`exists ... cur_ch cur_len cur_w, ch == cur_ch && ...`).

2. **Parameter current-vs-`@pre` mismatch in return VCs.**
   Using `store_string(s, str_l)` (current `s`) made the loop VCs consistent but left
   `return_wit_*` needing `store_string s str_l |-- store_string s_pre str_l`. First attempt
   `store_string(s@pre, str_l)` broke symexec (`cannot find program variable s` — the read
   `s[i]` no longer had `s` referenced). Fix: keep current `s` in `store_string` AND add the
   bridge `s == s@pre` to each invariant; QCP then substitutes `s -> s_pre` uniformly, so both
   sides of every VC (incl. returns) use `s_pre`.

3. **`sep_apply` side-goal bracket ("Cannot find witness").**
   `sep_apply (words_rows_heap_101_app_single ...)` followed by a bracketed `{ lia. }` for its
   `Zlength ptrs = Zlength rows` premise failed. Fix: fully apply the lemma by passing the
   length hypothesis inline (`... PreH19` / `... PreH18`), producing a premise-free entailment.

4. **`return_wit_2` open goals: `out_size` vs `Zlength rows`.**
   The size field / seg bounds carried `out_size` on the left but `Zlength output_rows` on the
   right; these are equal (`PreH12`+`PreH13`) but not syntactic. Fix: `assert (out_size =
   Zlength rows) by lia; rewrite` before `entailer!`.

## Key lemmas used (all from staged deps / builtin ArrayLib)
`split_scan_state_101_initial`, `..._step_delim_nonempty/_empty`, `..._step_nondelim_start/
_continue`, `..._final_empty/_nonempty`; `is_delim_z_101_true_32/_44`, `_false_from_neq`;
`word_payload_101_empty`, `word_payload_101_step_offset_c_string`, `word_row_101_unfold`,
`Zlength_word_payload_101`; `words_rows_heap_101_app_single`;
`problem_101_spec_z_words_output_rows_101`, `Zlength_words_output_rows_101_le`;
`CharArray.full_empty`, `CharArray.undef_full_to_undef_seg`, `PtrArray.undef_full_to_undef_seg`,
`PtrArray.seg_empty`.

## Result
All 19 manual VCs discharged with real proofs (no Admitted/Abort/Axiom/admit; forbidden-lemma
scan clean). Full dependency-ordered `coqc` sequence (deps -> goal -> proof_auto ->
proof_manual -> goal_check) compiles.
