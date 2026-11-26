# p066_digitSum Verification Issues and Resolutions

## Summary
End-to-end QCP verification of `p066_digitSum` completed successfully. The audit script (`run_audit.sh`) passes with all Coq artifacts compiling and no remaining proof obligations.

## Issues Encountered

### 1. Missing `strlen` call annotation
- **Symptom:** Symbolic execution failed because the call to `strlen(s)` did not relate its result to the spec parameter `len`.
- **Fix:** Added `/*@ where l = l, n = len */` to the `strlen(s)` call.

### 2. Loop invariant insufficient
- **Symptom:** Generated VCs could not relate the accumulating `sum` to the mathematical specification.
- **Fix:** Added a loop invariant tracking:
  - `0 <= i && i <= n`
  - `n == len`
  - `sum == sum_upper_upto i l`
  - the array contents and character-range preconditions

### 3. Hypothesis numbering shifted after invariant strengthening
- **Symptom:** After adding `Zlength l = len` to the invariant, hypothesis names in generated witnesses shifted, causing `exact H?` references and rewrite side-condition proofs to refer to wrong hypotheses.
- **Fix:** Re-inspected each witness context (using `coqtop`) and updated `p066_digitSum_proof_manual.v` to use the correct hypothesis names (`H3`, `H4`, `H5`, etc.) per witness.

### 4. Array indexing bounds and value translation
- **Symptom:** Safety/entailment witnesses reason about `Znth i (l ++ 0 :: nil) 0` while helper lemmas use `Znth i l 0`.
- **Fix:** Added helper lemma `Znth_app_l_zero` to translate array values, and used it in hypotheses and goals as needed.

### 5. Uppercase branch reasoning
- **Symptom:** Updating `sum` in the uppercase branch requires showing the new `sum` equals `sum_upper_upto (i + 1) l`.
- **Fix:** Added helper lemmas `sum_upper_upto_S_upper` and `sum_upper_upto_S_not_upper` (plus `is_upper_true/false_lt/false_gt`) to relate the stepwise sum to the recursive definition.

### 6. Post-loop return value
- **Symptom:** At return, the invariant gives `sum = sum_upper_upto i l` with `i = len`, but the spec expects `sum = sum_upper_list l`.
- **Fix:** Added helper lemma `sum_upper_upto_full` and rewrote `len` to `Zlength l` before applying it.

## Final State
- `run_audit.sh` returns `[audit] SUCCESS`.
- `p066_digitSum_proof_manual.v` contains no `Admitted`, `admit`, `Abort`, or standalone `Axiom`.
