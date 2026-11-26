# Issues Log — p135_can_arrange

## Case Summary

- **Target function**: `p135_can_arrange`
- **Problem**: Find the largest index `i` where `arr[i] <= i`; return -1 if none exists.
- **Spec file**: `deps/p135_can_arrange.v` (read-only, defines `can_arrange_hit`, `can_arrange_prefix`, `problem_135_pre`, `problem_135_spec`)
- **Proof type**: direct proof

## Annotation

The C file already had function-level `Require`/`Ensure` using `problem_135_pre` and `problem_135_spec`.
Added a single loop invariant using the existing `can_arrange_prefix` predicate:

```
exists max_v,
    max == max_v &&
    arr == arr@pre && arr_size == arr_size@pre &&
    0 <= i && i <= arr_size &&
    0 <= arr_size && arr_size < INT_MAX &&
    arr_size == Zlength(input_l) &&
    problem_135_pre(input_l) &&
    can_arrange_prefix(i, input_l, max_v) &&
    IntArray::full(arr, arr_size, input_l)
```

The invariant carries forward precondition facts (range, length, NoDup) and maintains the key logical property: `max_v` is the largest hit index in `[0, i)` (or -1 if none). This is a predicate-first annotation — no algorithm mirror in Rocq.

## Symexec

Symexec succeeded on the first run. Generated 4 manual VCs:
- `entail_wit_1`: loop invariant initialization (i=0, max=-1)
- `entail_wit_2_1`: loop step, hit branch (arr[i] <= i, max updated to i)
- `entail_wit_2_2`: loop step, no-hit branch (arr[i] > i, max unchanged)
- `return_wit_1`: loop exit (i = arr_size, prove problem_135_spec)

## Proof

All 4 VCs proved with real proof work:
- **entail_wit_1**: Unfold `can_arrange_prefix`/`can_arrange_hit`, split conjunctions, `lia` for arithmetic, `left; reflexivity` for `max = -1` disjunct, vacuous forall.
- **entail_wit_2_1**: Destructure old invariant; prove `can_arrange_prefix (i+1) input_l i` — `right` branch uses `can_arrange_hit` from the condition `Znth i input_l 0 <= i`; forall is trivial since `j < i+1` implies `j <= i`.
- **entail_wit_2_2**: Destructure old invariant; prove `can_arrange_prefix (i+1) input_l max_v` — forall case-splits on `j < i` (use old invariant) vs `j = i` (contradiction from `Znth i input_l 0 > i` vs `can_arrange_hit` requiring `<= i`).
- **return_wit_1**: From `i = arr_size_pre = Zlength input_l`, case-split on `max_v = -1` (left: vacuous, derive contradiction from `0 <= k` and `k <= -1`) vs `max_v <> -1` (right: `exists max_v`, use old invariant's hit and forall).

## Issues Encountered

1. **`repeat split` with `lia` solving disjunctions**: Initial attempt used `repeat split` followed by explicit bullet handling. Coq 8.20's `lia` is powerful enough to solve some `\/` and `forall` goals (e.g., `-1 = -1 \/ ...`), causing "No such goal" errors when subsequent `left. reflexivity.` had no goal. Fixed by using explicit `split; [tactic |]` chains instead of `repeat split`.

2. **`can_arrange_hit` folding**: When unfolding `can_arrange_prefix` in both goal and hypothesis, `can_arrange_hit` inside the hypothesis's `forall` remained folded while the goal's was unfolded, causing type mismatch when applying the old invariant's forall. Fixed by only unfolding `can_arrange_prefix` (not `can_arrange_hit`) in the goal, keeping `can_arrange_hit` folded for `apply`/`exact` compatibility, and selectively unfolding `can_arrange_hit` only where needed (e.g., `right; unfold can_arrange_hit; ...`).

## Final Verification

- symexec: success
- deps compilation: success
- goal.v compilation: success
- proof_auto.v compilation: success
- proof_manual.v compilation: success (no Admitted, no Axiom)
- goal_check.v compilation: success

Final Result: Success
