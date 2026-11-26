# Issues — verify_20260718_12243312598_p035_max_element

## Case summary
Target function `max_element(int* l, int l_size)` returns the maximum element of a
non-empty `int` array. The staged bare-spec deps `deps/p035_max_element.v` (read-only)
define:
- `problem_35_pre xs := xs <> []`
- `problem_35_spec xs o := In o xs /\ forall x, In x xs -> x <= o`  (o is the max)
- `problem_35_prefix xs i c := In c (firstn (Z.to_nat i) xs) /\ forall x, In x (firstn (Z.to_nat i) xs) -> x <= c`

The function contract (Require/Ensure) was kept unchanged. Only a loop
`Inv Assert` (verification annotation) was added; the executable C body is untouched.

## Annotation design
Loop invariant (added before the `for`):
```
0 < l_size@pre && l_size@pre < INT_MAX && l == l@pre && l_size == l_size@pre &&
1 <= i && i <= l_size &&
problem_35_prefix(xs, i, current) &&
IntArray::full(l, l_size, xs)
```
`problem_35_prefix(xs, i, current)` states `current` is a max of the first `i`
elements — exactly the maintained property. At `i = l_size` it collapses to
`problem_35_spec`. No `case_lib` helpers were needed; the deps spec is already
mathematical (no algorithm mirror).

## Symexec
`linux-binary/symexec ...` succeeded on the first run after adding the invariant.
Generated `p035_max_element_goal.v`, `p035_max_element_proof_auto.v`,
`p035_max_element_proof_manual.v`, `p035_max_element_goal_check.v`.

The 4 real manual obligations in `proof_manual.v` (the `_split_goal_*` lemmas are
QCP diagnostics left as `Proof. Abort.`):
1. `entail_wit_1` — init: `problem_35_prefix xs 1 (Znth 0 xs 0)`
2. `entail_wit_2_1` — preserve, `current < l[i]`: `problem_35_prefix xs (i+1) (Znth i xs 0)`
3. `entail_wit_2_2` — preserve, `current >= l[i]`: `problem_35_prefix xs (i+1) current`
4. `return_wit_1` — exit, `i = l_size`: `problem_35_spec xs current`

## Proof issues and resolutions

### Issue 1 — key `firstn` decomposition (preservation)
The preservation obligations need
`firstn (Z.to_nat (i+1)) xs = firstn (Z.to_nat i) xs ++ [Znth i xs 0]`
(valid for `0 <= i < Zlength xs`). Proved inline (as an `assert`, no top-level
helper) via `list_split_nth` to split `xs`, then `firstn_app` + `firstn_all2`
(to collapse `firstn (S n) (firstn n xs) = firstn n xs`) + `firstn_cons` +
`firstn_O`. Used `Z2Nat.inj_succ` to rewrite `Z.to_nat (i+1)` to `S (Z.to_nat i)`.
Probed this lemma in `.tmp/probe.v` first; it compiled.

### Issue 2 — list-literal scope clash
`[Znth i xs 0]` was parsed as `Z -> Prop` because the `sac`/`sets` scopes
(opened in the generated header) shadow the list `[ ]` notation. Fixed by writing
`((Znth i xs 0) :: nil)%list` (the `%list` annotation forces list scope, matching
the `majorityElement_proof_manual.v` pattern).

### Issue 3 — hypothesis name clash
`destruct PreH7 as [Hin Hmax]` put `Hin` in scope, then `intros x Hin` collided.
Renamed the second to `Hx`.

### Issue 4 — `firstn_app` has no `if`
Initial decomp attempt guessed `firstn_app` produced an `if`; it is actually a
direct equation `firstn n (l1 ++ l2) = firstn n l1 ++ firstn (n - length l1) l2`.
Removed the spurious `Nat.leb` case split and used `firstn_all2` instead.

## Final-check
Clean dependency-ordered compile (deps -> goal -> proof_auto -> proof_manual ->
goal_check) all exit 0. `proof_manual.v` has 4 `Qed.` real proofs, no `Admitted`,
no `Axiom`, no top-level helper declarations; `goal_check.vo` produced.

Reference examples consulted (allowed dirs):
`QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`,
`SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`,
`SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`,
`SeparationLogic/listlib/General/Length.v` (firstn/sublist lemmas),
`SeparationLogic/listlib/Base/Positional.v` (Znth/sublist defs).
