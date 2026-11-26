# Issues Log — p050_decode_shift

## Case
- Input C: `QCP_examples/CAV/verify_20260720_16115631311_p050_decode_shift/verify_20260720_16115631311_p050_decode_shift.c`
- Target function: `p050_decode_shift` (also `encode_shift` in same file)
- Coq dir: `SeparationLogic/examples/CAV/verify_20260720_16115631311_p050_decode_shift/`
- Proof type: direct proof (char array, Caesar-cipher shift decode)

## Issue 1: Symexec failed — loops lacked Inv Assert
- **Symptom**: `fatal error: Error: Lack of assertions in some paths for the loop!` at line 54 (encode_shift for loop).
- **Cause**: Both `encode_shift` and `p050_decode_shift` `for` loops had no `Inv Assert` annotation.
- **Fix**: Added `Inv Assert` to both loops. Invariant captures: `0 <= i <= n`, `n == len`, `s == s@pre`, input array unchanged (`CharArray::full(s@pre, len+1, app(l,cons(0,nil)))`), output array partially filled via existential `out_l` (`CharArray::full(out, i, sublist(0,i,out_l)) * CharArray::undef_seg(out, i, len+1)`), and all logical facts (`problem_50_pre`, `ascii_range`, `Zlength`, non-zero forall).
- **Reference**: `QCP_demos_LLM/chars.c`, `QCP_demos_LLM/sum.c`, `QCP_demos_LLM/array_cases.c` (array_copy1 invariant pattern with `@pre`).

## Issue 2: Empty proof_manual.v from first failed symexec
- **Symptom**: After fixing invariants and rerunning symexec, proof_manual.v was 0 bytes; symexec warned "manual proof file not updated. file open failed or file already exists."
- **Cause**: First failed symexec created an empty proof_manual.v; second run refused to overwrite it.
- **Fix**: Deleted the empty proof_manual.v, reran symexec → manual obligations (entail_wit, return_wit, safety_wit_4/6/7) written correctly.

## Issue 3: return_wit_1 had `s` vs `s_pre` mismatch
- **Symptom**: return_wit_1 pre used `CharArray.full s (...)` but post used `CharArray.full s_pre (...)` with no `s = s_pre` hypothesis — entailment unprovable.
- **Cause**: Invariant used `s` (current value) for the input pointer, but postcondition translates `s` to `s_pre` (entry value). Without `s == s@pre`, QCP could not connect them.
- **Fix**: Changed invariant to use `s@pre` in the spatial part and added `s == s@pre` as a pure fact (matching `array_copy1.c` pattern: `dest == dest@pre && src == src@pre`). Reran symexec → return_wit_1 now uses `s_pre` consistently.
- **Reference**: `QCP_demos_LLM/array_cases.c` array_copy1 invariant.

## Issue 4: Cross-workspace .vo conflict (p056)
- **Symptom**: Compiling deps `p050_decode_shift.v` failed: "Required library string_bridge matches several files in path (found .../p056.../deps/string_bridge.vo and .../p050.../deps/string_bridge.vo)."
- **Cause**: A concurrent workspace (p056_correct_bracketing) had compiled `string_bridge.vo` with the same bare module name; `-R examples SimpleC.EE` recursive scan + short-name resolution found both.
- **Resolution**: Temporarily removed p050's own `string_bridge.vo` to use p056's (identical source). Later the p056 workspace was cleaned up (its `.vo` files removed), eliminating the conflict. Final builds compile p050's own `string_bridge.v` with no conflict.
- **Boundary**: Did not modify p056 workspace source; only touched p050's own build artifacts.

## Issue 5: Proof tactic refinements
- **`split` on `/\` inside `sac` scope**: `split` after `unfold problem_50_*_spec` produced unexpected goal structure. Fixed by using `refine (conj _ _); [ ... | ... ]` to explicitly construct the conjunction proof.
- **`sublist_single` argument order**: First argument is the default element `d` (i.e., `sublist_single 0 i out_l_2`, not `sublist_single i out_l_2`).
- **`full_empty` adds extra pure conjunct**: `rewrite CharArray.full_empty` produces `"0 = 0" && emp`, adding an 11th pure subgoal in `split_pures` (handled with `lia`).
- **`sublist_self` side condition direction**: Hypothesis is `Zlength out_l_2 = len` but `sublist_self` needs `len = Zlength out_l_2`; used `by lia` instead of `by assumption`.
- **return_wit_1 pre already has `full` (not `seg`)**: Removed unnecessary `seg_to_full` and pointer-arithmetic `replace` steps; pre's `full out (len+1) (...)` matches post directly.

## Key proof structure (12 manual witnesses, 6 per function)
- **safety_wit_4/6/7** (pure arithmetic): Establish `97 <= Znth i l 0 <= 122` from `problem_50_pre` + `app_Znth1`; `Z.rem_bound_pos` for the modulo bound; `lia`.
- **entail_wit_1** (loop entry): `Exists (map shift_char l)`; `undef_full_to_undef_seg`; `full_empty`; cancel spatial; prove `Zlength (map f l) = len` and spec via `map_length` + `Znth_indep` + `map_nth`.
- **entail_wit_2** (loop body): `Exists out_l_2`; `signed_last_nbits_eq` to simplify the char cast; `sublist_split` + `sublist_single` to relate `sublist 0 (i+1)` to `sublist 0 i ++ [Znth i]`; cancel.
- **return_wit_1** (loop exit + terminator): `sublist_self` + `undef_seg_empty`; cancel; prove output non-zero via spec + `Z.rem_bound_pos`.

## Final state
- All 12 manual witness obligations discharged with real proofs (no `Admitted`, no extra `Axiom` in proof_manual.v).
- `goal_check.v` compiles (exit 0).
- No helper lemmas/definitions in proof_manual.v (only `proof_of_*` witness theorems).
- Original C implementation and function contracts unchanged; only verification annotations (Inv Assert) added.
