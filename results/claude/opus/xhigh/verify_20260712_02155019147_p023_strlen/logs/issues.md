# Issues — verify_20260712_02155019147_p023_strlen

## Case summary

- Target function: `p023_strlen` (C `strlen`: return length of a NUL-terminated string).
- Contract is fixed (function-level `Require`/`Ensure` unchanged). It models the buffer with
  `CharArray::full(str, n + 1, app(l, cons(0, nil)))`, i.e. logical content `l` (length `n`, all
  non-zero) followed by the terminating `0`, and uses the external predicates
  `problem_23_pre(l)` / `problem_23_spec(l, __return)` staged in
  `deps/p023_strlen.v` (`problem_23_spec l o := o = Zlength l`).
- Only verification annotation was added: the loop `Inv Assert`. Original executable program and
  contract preserved.

## Reference examples consulted

- `QCP_examples/LLM_bench/Engineering/string/strlen.c` and its proof
  `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v` — direct template
  for the strlen loop invariant and the `app_Znth1`/`app_Znth2` contradiction proofs. This case's
  contract uses `CharArray::full` (not `store_string`), so the invariant/resource were adapted.
- `QCP_examples/QCP_demos_LLM/chars.c` — CharArray loop-invariant style (`@pre` bridging, resource
  placement).
- `.agents/skills/annotation-filling/docs/builtin-array-string-support.md` — confirmed `CharArray`
  builtin predicate + `char_array.strategies` element-read strategy is what the contract already
  uses; no new memory predicate was introduced.

## Work log

### Annotation (annotation-filling / annotation-checking)

Added one `Inv Assert` before `while (1)`:

```
0 <= n && n < INT_MAX && Zlength(l) == n && problem_23_pre(l) &&
(forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
0 <= i && i <= n &&
str == str@pre &&
CharArray::full(str@pre, n + 1, app(l, cons(0, nil)))
```

Rationale (predicate-first, no algorithm mirror): the loop maintains the cursor bound
`0 <= i <= n`, the `@pre` bridge `str == str@pre`, the whole `CharArray` resource, and carries the
fixed pure facts (`Zlength l = n`, `problem_23_pre l`, the element-non-zero property) needed at
loop exit. No Rocq re-definition of the loop was required; the logical content is fully described
by the builtin `CharArray::full` predicate and the carried spec facts.

### Symbolic execution

- symexec succeeded on the first attempt (`Successfully finished symbolic execution`).
- Generated obligations: `safety_wit_1..4`, `entail_wit_1`, `entail_wit_2`, `return_wit_1`,
  `partial_solve_wit_1`. Auto-discharged all except two manual VCs:
  `p023_strlen_entail_wit_2` and `p023_strlen_return_wit_1`.

### Manual VC proofs (vc-checking / vc-proving)

Both discharged in `p023_strlen_proof_manual.v` with real proof work (no Admitted/Axiom/placeholder):

- `p023_strlen_entail_wit_2` (loop-step preservation): the only non-trivial goal is `i + 1 <= n`,
  i.e. `i < n`. Proof by case split: if `i = n` then
  `Znth n (app l (cons 0 nil)) 0 = Znth (n - Zlength l) (cons 0 nil) 0 = Znth 0 (cons 0 nil) 0 = 0`
  (via `app_Znth2` with `Zlength l = n`), contradicting the loop guard `str[i] != 0`. Remaining
  conjuncts are carried facts (`assumption`) or linear (`lia`); resource cancelled with `cancel`.

- `p023_strlen_return_wit_1` (return): need `i = n` and `problem_23_spec l i`. Proof: if `i < n`
  then `Znth i (app l (cons 0 nil)) 0 = Znth i l 0` (via `app_Znth1`), which the carried
  `forall k, 0<=k<n -> Znth k l 0 <> 0` makes non-zero — contradicting `str[i] == 0`; hence
  `i >= n`, and with `i <= n`, `i = n`. `problem_23_spec l i` unfolds to `i = Zlength l`, closed by
  `lia` from `i = n` and `Zlength l = n`.

### Final check

Dependency-ordered `coqc` sequence all passed (run serially, no step skipped):
`deps/p023_strlen.v` -> `p023_strlen_goal.v` -> `p023_strlen_proof_auto.v` ->
`p023_strlen_proof_manual.v` -> `p023_strlen_goal_check.v`.
`goal_check.v` compiling confirms every VC in `VC_Correct` is covered by proof_auto + proof_manual.
`grep -nE '\bAdmitted\b|\bAxiom\b'` on `p023_strlen_proof_manual.v`: none.

## Blockers

None. No `contract_program_mismatch_blocker`: the contract and program semantics agree
(the loop returns `n`, the string length).
