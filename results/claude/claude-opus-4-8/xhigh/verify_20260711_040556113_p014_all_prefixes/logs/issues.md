# issues.md — p014_all_prefixes

Case: `all_prefixes(char* str)` — build the vector of all prefixes (shortest→longest)
of the input C string. Proof style: predicate-first (direct proof), no `safeExec`/monad.

## Reference examples actually consulted
- C/annotation loop shape for filling an undef buffer prefix-by-prefix:
  `QCP_examples/LLM_bench/Engineering/string/memory.c` (memcpy body Inv: `full(dest,i,..) * undef_seg(dest,i,n)`).
- `which implies` array-split idiom referencing a loop index (program-var threading):
  `QCP_examples/QCP_demos_human/kmp_rel.c` (`exists l0, IntArray::full(...) && i<n which implies ...`).
- Two-D char-pointer array split/merge reference proof (missing_i / merge patterns):
  `SeparationLogic/examples/QCP_demos_LLM/two_d_char_ptr_array_proof_manual.v`.
- Array/string builtin lemmas: `SeparationLogic/SeparationLogic/ArrayLibCore.v`
  (`full_split_to_seg`, `seg_to_full`, `full_merge_to_full`, `undef_seg_split_to_undef_seg`),
  `SeparationLogic/SimpleC/StdLib/string_lib.v` (`store_string`, `c_string`, `Zlength_app_cons`).

## Issues encountered and resolutions

1. **Loop-invariant placement for a `for` loop.**
   Symptom: `fatal error: Expected loop after loop invariant`.
   Partial `Inv` must precede the loop keyword; for `for (int i=...)` the invariant is a full
   `Inv Assert` placed immediately BEFORE the `for` statement (the for-init var is in scope).
   Fix: use `Inv Assert` right before `for`.

2. **`which implies` duplicated / dropped the store of program var `i`.**
   Symptom: `dup_data_at_error(i)` (i only on RHS) then `cannot read value of program variable i`
   (i only on LHS). QCP requires every program variable in a `which implies` to appear
   SYMMETRICALLY on both sides. Fix: thread `i` via a pure fact (`0 <= i`, and later
   `i < string_length(str_l)`) on BOTH LHS and RHS; use a logical `string_length(str_l)` split
   point instead of program var `n` to avoid a second asymmetric variable.

3. **Builtin CharArray "append" strategy already merges `cur[i+1]='\0'`.**
   After the write the state is `full(cur, i+2, app(payload,[0]))` directly, so the planned
   cur-merge `which implies` LHS did not match. Fix: dropped that `which implies` and matched the
   real app-form in the downstream step.

4. **`which implies` cannot fold `cur`'s `CharArray.full` into the opaque `prefix_rows_heap_14`.**
   `which implies` must be fully strategy-solvable; a custom recursive heap predicate has no
   strategy, so `Partial Solve Failed`. Fix: dropped that `which implies` and let the loop
   back-edge entailment (`entail_wit_2`, a manual VC) absorb `cur` via the hand-proved snoc lemma
   `prefix_rows_heap_14_snoc`; the strategy pins `ptrs'` from the `PtrArray.seg` match so the
   opaque heap defers cleanly to manual proof.

5. **Missing `@pre` bridge / carried facts for the return VC.**
   `return_wit_1` needs `str = str@pre`, `out<>0`, `data<>0` (the last two not derivable in the
   empty-string case). Fix: added `str == str@pre && out != 0 && data != 0` to the `Inv Assert`.

6. **Two distinct `c_string` / `string_length` constants** (`naive_C_Rules.*` used by the deps
   predicates vs `SimpleC.StdLib.string_lib.*` used by the annotation), both `= s++[0]` / `Zlength s`.
   Symptom: `unfold c_string` / `lia` "Cannot find witness" because the goal held the *other*
   constant. Fix: unfold the qualified `naive_C_Rules.c_string` / `naive_C_Rules.string_length`
   where the deps predicates are involved, normalizing both to `Zlength`.

7. **`string_scope` capturing list `++`/`::` in lemma statements/tactics.**
   Symptom: `Found no subterm matching ... +:: ...`, type `string` expected. Fix: `(...)%list`
   annotations and explicit-argument rewrites (`Zlength_app_cons (l) (a)`).

8. **`String.prefix` is `{struct s2}`** so `prefix "" s2` does not reduce for variable `s2`.
   Fix: `destruct s2; reflexivity` in the base case of `prefix_append_self`.

9. **Witness binder renumbering after re-running symexec.** Adding pure facts to the source/undef
   `which implies` inserted extra `PreH` hypotheses, shifting `prefix_rows_state_14` / `Zlength ptrs`
   indices in `entail_wit_2` and `partial_solve_wit_7_pure`. Fix: re-read the regenerated goal and
   realigned the `intros` names/indices.

## Manual obligations discharged (all by real proof work)
- `entail_wit_1` (loop entry), `entail_wit_2` (back-edge heap snoc), `return_wit_1` (final spec),
  `partial_solve_wit_3_pure` / `partial_solve_wit_7_pure` (malloc/memcpy pure side-conditions),
  `which_implies_wit_1` (source split), `which_implies_wit_2` (undef buffer split),
  `which_implies_wit_3` (source merge).
- Key hand-proved lemmas: `problem_14_spec_z_prefix_rows_14` (main functional correctness, via
  `string_of_list_z_14` length/app homomorphism + `prefix_append_self`), `prefix_rows_14_snoc`,
  `prefix_rows_heap_14_snoc`, `Zlength_prefix_rows_14`, `Zlength_prefix_row_14`,
  `all_ascii_prefix_row_payload`, `sublist0_c_string_14`, `c_string_sublist_recombine_14`,
  `char_seg0_to_full`, `char_undef_seg0_to_full`.

No `contract_program_mismatch_blocker`: the Contract is satisfiable by the original program
(the math `problem_14_spec` for the `list Z`→`string` view was verified constructively).
