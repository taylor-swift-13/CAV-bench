# Verification Issues: p117_select_words

## Issue 1: Missing loop invariants caused symexec failure

- **Location**: `QCP_examples/CAV/verify_20260712_20483331565_p117_select_words/verify_20260712_20483331565_p117_select_words.c`, outer `for` loop at line 107 and inner copy loops.
- **Symptom**: `linux-binary/symexec` failed with:
  ```
  fatal error: Error: Lack of assertions in some paths for the loop! in ...p117_select_words.c:107:4
  ```
- **Root cause**: The staged C file contained function contracts and helper declarations but no `Inv Assert` for the main scan loop or the per-word copy loops, so symbolic execution could not establish inductive invariants.
- **Resolution**: Added predicate-first annotations using the spec predicates already defined in `deps/p117_select_words.v` (`select_scan_state_117`, `select_current_117`, `word_payload_117`, `word_row_117`, `select_words_rows_heap_117`). The invariant tracks the scan position `i`, current word start/count, output size, and the heap layout of already-allocated result rows. Assertions were added at branch merge points and after the trailing-word handling.
- **After fix**: `symexec` completed successfully and generated the four target `.v` files.

## Issue 2: Empty `p117_select_words_proof_manual.v`

- **Location**: `SeparationLogic/examples/CAV/verify_20260712_20483331565_p117_select_words/p117_select_words_proof_manual.v`.
- **Symptom**: After symexec the manual proof file was empty (0 bytes). `coqc p117_select_words_goal_check.v` failed with:
  ```
  The field proof_of_is_consonant_char_return_wit_1 is missing in ...VC_Correctness.
  ```
- **Root cause**: `proof_auto.v` only contains admitted placeholders for safety and partial-solve witnesses; all return witnesses and entail witnesses are manual obligations and were not yet provided.
- **Resolution**: Provided real proofs for all 55 manual witnesses in `p117_select_words_proof_manual.v`, including helper lemmas (`select_words_rows_heap_117_app_single`, `count_consonants_z_117_nonneg`, etc.) used by the witness proofs.
- **After fix**: `p117_select_words_goal_check.v` compiles successfully.

## Issue 3: Forbidden lemma `derivable1_sepcon_comm` in manual proof

- **Location**: `p117_select_words_proof_manual.v`, line 54, in helper lemma `select_words_rows_heap_117_app_single`.
- **Symptom**: Final forbidden-lemma scan flagged `rewrite derivable1_sepcon_comm.`
- **Root cause**: The original proof used a commutativity rewrite that appears on the forbidden lemma list.
- **Resolution**: Replaced the rewrite with `cancel (CharArray.full p (Zlength row) row).` followed by `entailer!.`, which proves the same goal without invoking the forbidden lemma.
- **After fix**: Recompiled `p117_select_words_proof_manual.v` and `p117_select_words_goal_check.v` successfully; forbidden-lemma scan reports no hits.

## Final State

- `run_audit.sh` passes (source integrity + symexec + full coqc sequence).
- Dependency-ordered coqc sequence succeeds: `deps/p117_select_words.v` → `p117_select_words_goal.v` → `p117_select_words_proof_auto.v` → `p117_select_words_proof_manual.v` → `p117_select_words_goal_check.v`.
- `p117_select_words_proof_manual.v` contains no `Admitted` and no forbidden lemmas.
