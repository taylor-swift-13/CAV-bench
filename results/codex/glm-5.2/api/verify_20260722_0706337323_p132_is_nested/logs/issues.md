# Issues Log: p132_is_nested

## Case Summary
- **Input C**: `verify_20260722_0706337323_p132_is_nested.c`
- **Target function**: `p132_is_nested`
- **Proof type**: direct proof
- **Spec source**: read-only deps `p132_is_nested.v` (defines `subseq_step`, `subseq_state_list`, `subseq_state_prefix`, `problem_132_spec`)

## Annotation Design
The C program implements a state machine tracking nested bracket subsequences `[[]]`. The spec (read-only deps) defines the problem via `subseq_state_list 0 s = 4`. The key invariant connects the C `state` variable to the spec's `subseq_state_prefix(i, l)`:

```
state == subseq_state_prefix(i, l)
```

Supporting facts in the invariant: `str == str@pre`, `n == len`, `Zlength(l) == len`, `0 <= i && i <= n`, `0 <= len && len < INT_MAX`, `forall k, no-null-chars`, `CharArray::full(str, len+1, app(l, [0]))`.

## Lib Helper Lemmas (`p132_is_nested_lib.v`)
Created `p132_is_nested_lib.v` as `common_case_formal_lib` with mathematical properties of `subseq_state_prefix`:
- `subseq_state_list_app`: fold-app decomposition
- `subseq_state_prefix_zero`: prefix at index 0 equals 0
- `firstn_S_cons`: firstn (S n) l = firstn n l ++ [nth n l d]
- `subseq_state_prefix_step`: prefix at i+1 equals subseq_step applied to prefix at i
- `subseq_state_prefix_full`: prefix at Zlength l equals full state list
- `subseq_step_range`, `subseq_state_list_range`, `subseq_state_prefix_range`: state values always in {0,1,2,3,4}

All lemmas describe mathematical properties, not C algorithm mirrors.

## Issues Encountered

### 1. `firstn_S_cons` proof - simpl over-reduction
**Problem**: `simpl` over-reduced `firstn (S n) rest` to a `match` form, preventing `rewrite IH`.
**Fix**: Used `replace ... with ... by reflexivity` for definitional steps instead of `simpl`.

### 2. `Z2Nat.id` vs `Nat2Z.id` naming
**Problem**: `Z2Nat.id` lemma name not found in Coq 8.20.1.
**Fix**: Used `Nat2Z.id` (correct name for `Z.to_nat (Z.of_nat n) = n`).

### 3. Ltac `state` variable not in global environment
**Problem**: Ltac definitions referencing `state` (a local proof variable) failed at definition time.
**Fix**: Used pattern variables `?s` in Ltac `match goal with` patterns.

### 4. `?_` invalid in Ltac patterns
**Problem**: `?_` syntax not valid in `match goal with` patterns.
**Fix**: Used named pattern variables (`?v`, `?stval`, etc.).

### 5. Hypothesis name shifting across VCs
**Problem**: Each loop-step VC has different precondition counts (due to `state <> X` guards), causing hypothesis name shifts.
**Fix**: Wrote each proof with explicit hypothesis names matching the precondition order for that specific VC.

## Reference Examples Used
- `QCP_examples/QCP_demos_LLM/chars.c` - CharArray annotation patterns
- `QCP_examples/QCP_demos_LLM/majorityElement.c` - Inv Assert with logical properties, proof structure
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_lib.v` - Helper lemma patterns
- `SeparationLogic/auxlibs/ListLib.v` - `app_Znth1`, `Zlength_correct` lemmas
- `SeparationLogic/listlib/Base/Positional.v` - `Znth` definition (`nth (Z.to_nat n) l a`)
