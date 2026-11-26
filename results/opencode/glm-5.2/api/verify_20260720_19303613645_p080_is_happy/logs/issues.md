# Issues Log

## Case: p080_is_happy

### Summary
Verified the `p080_is_happy` C function, which checks if a string is "happy" (length >= 3 and every 3 consecutive characters are distinct).

### Annotation Work
- **Input**: The C file had `Require`/`Ensure` specs but no loop invariant.
- **Added**: `Inv Assert` for the `for (i = 2; i < n; i++)` loop with:
  - Loop bounds: `2 <= i && i <= n && 3 <= n`
  - Key logical properties: `happy_prefix(i, l)` (all windows ending at positions 2..i-1 are happy) and `happy_adjacent(i, l)` (Znth(i-1) ≠ Znth(i-2))
  - Memory resource: `CharArray::full(s, len + 1, app(l, cons(0, nil)))`
  - Non-zero property and length constraints
- **Key insight**: The invariant `3 <= n` was needed for the return-1 case (loop exit) to prove `3 <= Zlength l` in `problem_80_spec l 1`.

### Symexec
- Ran symexec once after adding the loop invariant. Generated 7 manual VCs:
  - 2 entailment witnesses (loop init, loop step)
  - 5 return witnesses (loop exit/return 1, two return-0 in loop body, return-0 for s[0]==s[1], return-0 for n<3)

### Proof Work
- **7 manual VCs** in `p080_is_happy_proof_manual.v`, all proven with real proofs (no Admitted/Axiom).
- **Key challenges**:
  1. **`app_Znth1` conversion**: The premises use `Znth k (l ++ [0]) 0` but the spec uses `Znth k l 0`. Used `app_Znth1` lemma (from `ListLib.General.Length`) to convert. The section variable `d` in `app_Znth1` required using `apply app_Znth1` (not explicit arguments) for correct unification.
  2. **Arithmetic simplification in Znth**: Terms like `j + 2 - 1` inside `Znth` needed `replace` to simplify to `j + 1` before `assumption`/`lia` could match.
  3. **`bool_of` reduction**: Used `replace (bool_of 0) with false by reflexivity` and `replace (bool_of 1) with true by reflexivity` to reduce the `match` in `problem_80_spec`.
  4. **`<>` symmetry**: `lia` and `congruence` couldn't directly prove `a <> b` from `b <> a` when terms had unnormalized arithmetic. Used `replace` to normalize terms, then `lia` succeeded for the normalized form.
  5. **`match goal with` for hypothesis lookup**: Used `assert (Hhp : happy_prefix len l) by assumption` instead of `match goal with` for more reliable hypothesis discovery.

### Reference Examples Consulted
- `QCP_demos_LLM/chars.c` - CharArray with loop invariant pattern
- `QCP_demos_LLM/kmp_rel.c` - CharArray::full with string operations
- `QCP_demos_LLM/majorityElement_proof_manual.v` - proof tactic patterns (pre_process, split_pure_spatial, cancel, dump_pre_spatial)
- `CAV/verify_20260720_19213224793_p100_make_a_pile/p100_make_a_pile_proof_manual.v` - app_Znth1/app_Znth2 usage with CharArray

### Final Status
- All 7 manual VCs proven with real proofs.
- `goal_check.v` compiles successfully.
- No `Admitted` or extra `Axiom` in `proof_manual.v`.
- No temporary files remaining.

Final Result: Success
