# Issues — p048_is_palindrome (verify_20260623_03135026572)

## Case summary
- Target function: `p048_is_palindrome` (two-pointer palindrome check over a NUL-terminated char array).
- Contract: `problem_48_spec(l, ret) := bool_of ret = true <-> palindrome l`, where
  `palindrome l := forall k, 0 <= k < Zlength l -> k < Zlength l - 1 - k -> Znth k l 0 = Znth (Zlength l - 1 - k) l 0`.
- Contract preserved unchanged (audit `source integrity passed`).

## Annotation work
- Original staged C had no loop invariant; symexec reported `Lack of assertions in some paths for the loop!` at the `while (i < j)`.
- Added a single `Inv Assert` capturing the hidden property of the two-pointer scan:
  - `j == n - 1 - i` (mirror-index relation),
  - `0 <= i <= n`, `0 <= j < n`,
  - the palindrome-prefix property `forall k, 0 <= k < i -> Znth k l 0 = Znth (n - 1 - k) l 0`,
  - preserved preconditions (`Zlength l = n`, `ascii_range l`, nonzero condition, `problem_48_pre l`) and the `CharArray::full` resource.
- Reference style: `QCP_examples/QCP_demos_LLM/chars.c`, `sum.c`, `majorityElement.c` (predicate-first, `Znth`/`Zlength` facts in invariant, `@pre` bridge only for the C parameter `text`).

### Annotation pitfalls hit
1. `n` is a `With`-bound logical variable, NOT a C variable — writing `n == n@pre` caused a parse error (`Expected C expression`). Fixed by using `n` directly and only bridging the C parameter `text == text@pre`.
2. Rocq equality in annotation must use `==`, not `=` (parse error `unexpected PT_EQ`).

## Symexec
- After fixing the invariant, symexec finished cleanly and generated `goal.v`, `proof_auto.v`, `goal_check.v`, and a fresh `proof_manual.v` (the staged 0-byte manual had to be removed first because symexec refuses to overwrite an existing manual file).

## Manual proof obligations (4)
All in `p048_is_palindrome_proof_manual.v`, all discharged with `Qed` (no `Admitted`/`Axiom`):
- `entail_wit_2` — loop-step preservation of the invariant. Spatial `CharArray.full` framed via `cancel`; the extended `forall k, 0<=k<i+1` conjunct splits on `k =? i`: the `k = i` case converts `Znth i (l ++ 0::nil) 0 = Znth j (l ++ 0::nil) 0` via `app_Znth1` and uses `j = n-1-i`; the `k < i` case reuses the old prefix-forall.
- `return_wit_1` — loop exit (`i >= j`), return 1. Proves `palindrome l` by instantiating the prefix-forall at `k` (using `2k < n-1 <= 2i` to get `k < i`), then `problem_48_spec l 1` via `bool_of 1 = true`.
- `return_wit_2` — mismatch, return 0. Proves `~ palindrome l`: from `Znth i (l++0::nil) 0 <> Znth j (l++0::nil) 0`, `app_Znth1` on both sides plus `j = n-1-i` and `i < j` gives `Znth i l 0 <> Znth (n-1-i) l 0`, contradicting `palindrome l` instantiated at `k = i`.
- `return_wit_3` — empty string (`retval = 0`, `retval = n` ⇒ `n = 0`), return 1. `palindrome l` is vacuous since `Zlength l = 0`.

### Proof pitfalls hit
1. `problem_48_pre l` (= `True`) is auto-simplified by `split_pures`, shifting conjunct order; switched to `split_pures; dump_pre_spatial; try (assumption || lia)` so the easy conjuncts close regardless of order, leaving only the hard conjunct.
2. `match goal with` patterns using `app l (cons 0 nil)` failed to match the displayed `l ++ 0 :: nil` form; switched to the `rewrite app_Znth1 in H by lia` idiom (as in `sortArray_proof_manual.v`) to avoid explicit list arguments and the `0` (nat vs Z) ambiguity.
3. `intros H` clashed with the existing precondition hypothesis `H`; renamed to `intros Hb`. Match bindings renamed to `Hinv` to avoid clashes with existing `H`.

## Final check
- Full dependency-ordered coqc sequence (deps → goal → proof_auto → proof_manual → goal_check) compiles with exit 0.
- `run_audit.sh` reports `[audit] SUCCESS` (source integrity + symexec + full coqc).
- `proof_manual.v` contains no `Admitted` and no extra `Axiom` (only the `Axioms` module import in the prelude).

## Blockers
None. No `contract_program_mismatch_blocker`.
