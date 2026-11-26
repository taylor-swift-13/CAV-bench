# Issues Log

## Case: p042_incr_list

### Summary
Verified `p042_incr_list` function: increments each element of an input int array by 1 and returns the result in a newly allocated IntArray struct.

### Annotation Work
- **Initial state**: The annotated C had a `for` loop (`data[i] = l[i] + 1`) without a loop invariant, causing symexec to fail with "Lack of assertions in some paths for the loop!"
- **Fix**: Added `Inv Assert` before the loop following the `array_copy1` pattern from `QCP_examples/QCP_demos_LLM/array_cases.c`:
  - Used `IntArray::seg(data, 0, i, map_incr(sublist(0, i, input_l)))` for the written portion
  - Used `IntArray::undef_seg(data, i, l_size@pre)` for the unwritten portion
  - Preserved `IntArray::full(l, l_size@pre, input_l)` for the input array
  - Tracked struct fields with `data_at(&(out -> data), data) * data_at(&(out -> size), l_size@pre)`
  - Included `list_incr_int_range(input_l)` to support overflow safety proof

### Symexec
- After adding the invariant, symexec generated 4 manual proof obligations:
  - `safety_wit_3`: overflow check for `l[i] + 1`
  - `entail_wit_1`: loop entry (undef_full → undef_seg + empty seg)
  - `entail_wit_2`: loop step (extend seg with incremented element)
  - `return_wit_1`: loop exit (seg → full, prove problem_42_spec)

### Proof Work
- **safety_wit_3**: Applied `list_incr_int_range` hypothesis with `0 <= i < Zlength input_l` to derive `INT_MIN <= Znth i input_l 0 + 1 <= INT_MAX`.
- **entail_wit_1**: Converted `undef_full` to `undef_seg(0, n)` via `IntArray.undef_full_to_undef_seg`, created empty seg via `IntArray.seg_empty`, cancelled matching resources.
- **entail_wit_2**: Key algebraic step: `map_incr(sublist(0, i+1, input_l)) = map_incr(sublist(0, i, input_l)) ++ [Znth i input_l 0 + 1]` via `sublist_split`, `sublist_single`, and `map_app`. Then cancelled matching resources.
- **return_wit_1**: Set `i = l_size_pre`, used `sublist_self` to get `map_incr(input_l)`, `undef_seg_empty` for empty tail, `seg_to_full` to convert seg to full. Proved `problem_42_spec(input_l, map_incr input_l)` via helper lemmas `Zlength_map_incr` and `map_incr_Znth`.

### Helper Lemmas Added
- `Zlength_map_incr`: `Zlength (map_incr l) = Zlength l`
- `map_incr_Znth`: `Znth j (map_incr l) 0 = Znth j l 0 + 1` for in-range j
- `map_incr_app`: `map_incr (l1 ++ l2) = map_incr l1 ++ map_incr l2`
- `problem_42_spec_map_incr`: `problem_42_spec input_l (map_incr input_l)`

### Reference Cases Used
- `QCP_examples/QCP_demos_LLM/array_cases.c` (array_copy1): pattern for `seg` + `undef_seg` invariant
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`: proof tactics for `seg_single`, `seg_merge_to_seg`, `seg_to_full`, `undef_seg_empty`, `sublist_split`, `sublist_single`, `sublist_self`

### Issues Encountered
1. Initial symexec failure: missing loop invariant → fixed by adding Inv Assert
2. `map_nth_len` default value inference: needed explicit `dy := 0` argument
3. `sublist_self` argument direction: needed `eq_sym` on length hypothesis
4. Non-arithmetic pure facts (e.g., `list_incr_int_range`) couldn't be solved by `lia`; used `solve [lia | assumption | ...]`

### Final State
- All 4 manual proof obligations discharged with real proofs (no Admitted/Axiom)
- Full QCP final-check sequence passes: deps → goal → proof_auto → proof_manual → goal_check
