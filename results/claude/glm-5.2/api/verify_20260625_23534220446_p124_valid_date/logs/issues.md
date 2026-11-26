# Issues

## 1. Missing string_bridge.v in deps
- **Symptom**: `Cannot find a physical path bound to logical path string_bridge`
- **Root cause**: The deps directory was staged without `string_bridge.v`, which is required by `p124_valid_date.v` (`Require Export string_bridge`)
- **Fix**: Copied `string_bridge.v` from p051 case's deps (common library file)

## 2. `sets` scope `<>` breaks setoid rewriting
- **Symptom**: `Error: The relation (fun x y : Z => x <> y) is not a declared reflexive relation`
- **Root cause**: The `SetsClass.SetsClass` import defines `<>` in a way that conflicts with `rewrite` on propositions involving `<>` in the context
- **Workaround**: Use `transitivity` + `f_equal` + `exact` instead of `rewrite` when `<>` hypotheses are present. Clear `<>` hypotheses before `rewrite`.

## 3. List notation `[...]` conflicts with `sets` scope
- **Symptom**: `Syntax error: ']' expected after [term level 200]`
- **Fix**: Use explicit `cons` notation (`a :: b :: nil`) instead of `[a; b]`

## 4. `destruct` pattern syntax
- **Symptom**: `Expects a disjunctive pattern with 2 branches`
- **Fix**: Use `[| z0 l1]` (with `|`) instead of `[z0 l1]` for list destruct

## 5. Complex return witness proofs (return_wit_1 through 17)
- **Status**: In progress
- **Challenge**: Proving `problem_124_spec l 0/1` requires:
  - Decomposing `l` into 10 elements
  - Extracting digit/separator constraints from `date_prefix_valid`
  - Evaluating the match in `problem_124_spec`
  - Connecting Z-level (C) to nat/ascii-level (spec)
- **Approach**: Decompose l, use `simpl` to evaluate match, use digit parsing lemmas

## 6. `assumption` fails to find `date_prefix_valid i l`
- **Symptom**: `Tactic failure: Cannot find witness` when using `assumption` to find `date_prefix_valid i l`
- **Root cause**: Under investigation. The hypothesis exists in context (verified via `Show`) but `assumption`/`auto`/`eassumption` can't find it.
- **Workaround**: Use explicit hypothesis names (e.g., `pose proof H10 as Hdpv`)
