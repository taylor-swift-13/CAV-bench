# Issues Log — p042_incr_list (verify_20260721_21100620870_p042_incr_list)

## Case Summary
- Target function: `p042_incr_list`
- Verification mode: direct proof
- Input: list Z -> list Z (increment each element by 1)

## Issue 1: Missing loop invariant (symexec failure)
- **Symptom**: `fatal error: Error: Lack of assertions in some paths for the loop!` at the `for` loop (line 61).
- **Root cause**: The staged C file had function-level `Require`/`Ensure` but no `Inv Assert` for the `for (i = 0; i < l_size; ++i) data[i] = l[i] + 1;` loop.
- **Fix**: Added `Inv Assert` following the `array_copy1` pattern from `QCP_examples/QCP_demos_LLM/array_cases.c`. The invariant tracks:
  - Loop counter range `0 <= i <= l_size@pre`
  - Struct field ownership `data_at(&(out->data), data) * data_at(&(out->size), l_size@pre)`
  - Written prefix `IntArray::seg(data, 0, i, sublist(0, i, map_incr(input_l)))`
  - Unwritten suffix `IntArray::undef_seg(data, i, l_size@pre)`
  - Input array preserved `IntArray::full(l@pre, l_size@pre, input_l)`
  - Overflow safety `list_incr_int_range(input_l)`
- **Reference**: `QCP_examples/QCP_demos_LLM/array_cases.c` (array_copy1), `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

## Issue 2: proof_manual.v not generated (pre-existing empty file)
- **Symptom**: `Warning: manual proof file not updated. file open failed or file already exists.`
- **Root cause**: An empty `proof_manual.v` from staging blocked symexec from writing witness obligations.
- **Fix**: Deleted the empty file and re-ran symexec to generate the 4 manual witness obligations.

## Issue 3: map_nth rewrite failure (beta-redex)
- **Symptom**: `Error: Found no subterm matching "nth ?M (map ?f ?l) (?f ?d)" in the current goal.`
- **Root cause**: `rewrite map_nth` failed because the default value `(fun x => x + 1) 0` was an unreduced beta-redex that didn't syntactically match the `?f ?d` pattern.
- **Fix**: Used `exact (map_nth (fun x : Z => x + 1) l 0 (Z.to_nat i))` instead, which relies on conversion (beta-equivalence) rather than syntactic matching.

## Issue 4: Zlength_map_incr apply failure
- **Symptom**: `Unable to unify "Zlength (map_incr ?l) = Zlength ?l" with "Zlength (map_incr input_l) = l_size_pre".`
- **Root cause**: `apply Zlength_map_incr` couldn't unify because `l_size_pre ≠ Zlength input_l` syntactically.
- **Fix**: Changed to `rewrite Zlength_map_incr` which rewrites `Zlength (map_incr input_l)` to `Zlength input_l`, then used the hypothesis `l_size_pre = Zlength input_l`.

## Issue 5: sublist_split side condition rewrite
- **Symptom**: `Error: Found no subterm matching "Zlength (map_incr input_l)" in the current goal.`
- **Root cause**: `rewrite Hlm; lia` as the `by` tactic for `sublist_split` failed on the first side condition (`0 <= 0 <= i`) which doesn't contain `Zlength (map_incr input_l)`.
- **Fix**: Changed to `try rewrite Hlm; lia` so the rewrite silently skips side conditions that don't contain the target subterm.

## Manual VC Summary
4 manual witness obligations, all proved with genuine proof work:
1. `safety_wit_3` — overflow safety for `l[i] + 1`, discharged via `list_incr_int_range` hypothesis.
2. `entail_wit_1` — loop initialization: `undef_full` splits to `seg(0,0,nil) * undef_seg(0,n)`.
3. `entail_wit_2` — loop step: `sublist_split` + `sublist_single` + `map_incr_Znth` lemma.
4. `return_wit_1` — return: `i = l_size_pre`, `sublist_self`, `undef_seg_empty`, `seg_to_full`, plus `problem_42_spec_map_incr` for the spec.

## Helper lemmas (local to proof_manual.v)
- `Zlength_map_incr`: `Zlength (map_incr l) = Zlength l` (via `map_length`)
- `map_incr_Znth`: `0 <= i < Zlength l -> Znth i (map_incr l) 0 = Znth i l 0 + 1` (via `nth_indep` + `map_nth`)
- `problem_42_spec_map_incr`: `problem_42_spec input_l (map_incr input_l)` (via the above two)

## Final Check
- symexec: success
- deps -> goal -> proof_auto -> proof_manual -> goal_check: all compile
- No Admitted, no extra Axiom in proof_manual.v or deps/p042_incr_list.v

Final Result: Success
