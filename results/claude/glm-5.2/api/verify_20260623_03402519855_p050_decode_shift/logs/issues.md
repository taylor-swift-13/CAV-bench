# Issues Log

## Case: p050_decode_shift

### Issue 1: Missing loop invariants
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!" at line 54 (encode_shift loop)
- **Root cause**: Both `encode_shift` and `p050_decode_shift` loops lacked `Inv Assert` annotations
- **Fix**: Added `Inv Assert` to both loops tracking:
  - Written prefix via `CharArray::full(out, i, out_l0)` with per-element relation to `encode_shift_char`/`decode_shift_char`
  - Undefined suffix via `CharArray::undef_seg(out, i, n + 1)`
  - Input array preservation via `CharArray::full(s, n + 1, app(l, cons(0, nil)))`
  - Supporting facts: `problem_50_pre(l)`, `ascii_range(l)`, non-zero, range constraints

### Issue 2: Empty proof_manual.v not regenerated
- **Symptom**: symexec generated empty `proof_manual.v` because file pre-existed
- **Fix**: Deleted empty file and re-ran symexec to generate proper manual proof obligations

### Issue 3: `.vo` file conflicts from parallel cases
- **Symptom**: `coqc` failed with "Required library string_bridge matches several files in path" due to `.vo` files from another CAV case (p017_parse_music)
- **Fix**: Cleaned `.vo` build artifacts from other CAV case directories before recompiling

### Issue 4: Proof tactics for separation logic
- **Symptom**: Various tactic failures during proof development
- **Issues and fixes**:
  - `split_pures` failed on pure-only goals → used `apply _derivable1_andp_intros` directly
  - `lia` couldn't handle `Z.rem` → used `Z.rem_bound_pos` to establish bounds first, then `lia`
  - `simpl` didn't simplify `Znth 0 (x :: nil) 0` → used `Znth0_cons` lemma
  - `subst i` used wrong equation (`Zlength out_l0 = i` instead of `i = len`) → used `rewrite Hi in *` instead
  - `++` notation conflicted between `string_scope` and `list` scope → used explicit `app`/`cons`
  - `cancel` failed with `undef_seg` → needed `subst retval_2` and `rewrite (CharArray.undef_seg_empty out (len + 1))` first

### Final state
- All 12 manual proof obligations discharged with real proofs
- No `Admitted` or `Axiom` in `proof_manual.v`
- Full compilation sequence passes
