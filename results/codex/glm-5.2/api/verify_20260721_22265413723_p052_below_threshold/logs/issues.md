# Issues Log — p052_below_threshold

## Case Summary

Verify `p052_below_threshold`: returns 1 if all array elements are below threshold `t`, 0 otherwise.
Direct proof mode. Spec already staged in `deps/p052_below_threshold.v` (read-only).

## Annotation

Added loop invariant expressing the core mathematical property: all elements in `input_l[0..i-1]` are below threshold `t`.

```c
/*@ Inv Assert
    0 <= i && i <= l_size &&
    l == l@pre && l_size == l_size@pre && t == t@pre &&
    0 <= l_size && l_size < INT_MAX &&
    (forall (j: Z), (0 <= j && j < i) => (input_l[j] < t)) &&
    IntArray::full(l, l_size, input_l)
*/
```

Reference examples consulted: `QCP_demos_LLM/sum.c` (forall + array scan pattern), `QCP_demos_LLM/majorityElement.c` (predicate-first invariant with forall).

## Issue 1: Znth syntax in annotation

- **Symptom**: symexec parse error at `Znth j input_l 0` in the invariant.
- **Cause**: QCP annotation parser expects function-call syntax with parentheses/commas (`Znth(j, input_l, 0)`) or bracket notation (`input_l[j]`), not Curried application.
- **Fix**: Used bracket notation `input_l[j]` (translates to `Znth j input_l 0` in generated goal), consistent with `sum.c` examples.
- **Rerun**: symexec succeeded after fix.

## Issue 2: Empty proof_manual.v on first symexec

- **Symptom**: symexec warning "manual proof file not updated. file open failed or file already exists." proof_manual.v was 0 bytes.
- **Cause**: Runner had pre-staged an empty proof_manual.v; symexec does not overwrite existing manual files.
- **Fix**: Deleted the empty file and re-ran symexec, which generated the proper template with 3 Admitted obligations.

## Issue 3: match goal syntax conflict

- **Symptom**: `match goal with | H : ... => ...` fails with "Syntax error: ',' or '|-' expected (in [match_context_rule])."
- **Cause**: The separation logic framework (`naive_C_Rules` / `sac` scope) redefines `match`, so Coq's `match goal` cannot be used directly in proof scripts.
- **Fix**: Replaced `match goal` forall-hypothesis lookup with `eauto`, which successfully finds and applies the universally quantified invariant hypothesis.

## Manual VC Proofs

### entail_wit_2 (loop step preservation)
Pre: `Znth i input_l 0 < t_pre` and `forall j, 0<=j<i -> Znth j input_l 0 < t_pre`.
Post: `forall j, 0<=j<i+1 -> Znth j input_l 0 < t_pre`.
Proof: cancel spatial; lia for arithmetic; case split `j = i` (use element hypothesis) vs `j < i` (use forall via eauto).

### return_wit_1 (return 1 — all below threshold)
Pre: `i >= l_size` so `i = l_size`; forall j, 0<=j<i -> below t; `Zlength input_l = l_size` (from IntArray.full_Zlength).
Post: `problem_52_spec input_l t_pre true` = forall k, 0<=k<Zlength input_l -> below t.
Proof: Right (select 1<>0 branch); unfold spec; split iff; prove forall by deriving `0<=k<i` via lia then eauto.

### return_wit_2 (return 0 — found element >= t)
Pre: `Znth i input_l 0 >= t_pre`; `0 <= i < l_size`; `Zlength input_l = l_size`.
Post: `problem_52_spec input_l t_pre false` = ~(forall k, ...).
Proof: Left (select 0=0 branch); unfold spec; split iff; specialize forall at i to get contradiction via lia; discriminate for vacuous direction.

## Final Check

- symexec: success
- deps compile: success
- goal compile: success
- proof_auto compile: success
- proof_manual compile: success (no Admitted, no extra Axiom)
- goal_check compile: success
- .aux cleanup: done

Final Result: Success
