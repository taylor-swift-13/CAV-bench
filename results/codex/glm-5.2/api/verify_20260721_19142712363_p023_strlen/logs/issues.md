# Issues Log — p023_strlen

## Case
- Input C: `QCP_examples/CAV/verify_20260721_19142712363_p023_strlen/verify_20260721_19142712363_p023_strlen.c`
- Target function: `p023_strlen`
- Coq dir: `SeparationLogic/examples/CAV/verify_20260721_19142712363_p023_strlen`

## Issue 1: Missing loop invariant
- **Symptom**: The original C file had a `while(1)` loop with `break` but no `Inv Assert`.
- **Root cause**: Annotation was incomplete — the loop invariant was not supplied.
- **Fix**: Added `Inv Assert` before the `while(1)` loop with:
  - Index range: `0 <= i && i <= n`
  - `@pre` bridge: `str == str@pre`
  - Length relation: `Zlength(l) == n`
  - Precondition preservation: `problem_23_pre(l)`
  - Non-zero prefix property: `forall k, 0 <= k < i => Znth(k, l, 0) != 0`
  - Memory shape: `CharArray::full(str, n + 1, app(l, cons(0, nil)))`

## Issue 2: Symexec parse error with `n@pre`
- **Symptom**: `fatal error: Expected C expression` at the `while` line.
- **Root cause**: The invariant initially contained `n == n@pre`, but `n` is a Coq spec variable (from `With l n`), not a C variable, so `@pre` is invalid for it.
- **Fix**: Removed `n == n@pre` from the invariant. Kept `str == str@pre` since `str` is a C parameter.

## Issue 3: Manual VC proofs
- **entail_wit_2** (loop step): Needed to prove `i+1 <= n` (i.e., `i < n`) and extend the `forall` to `i+1`.
  - Key reasoning: If `i = n`, then `Znth n (l ++ [0]) 0 = 0` (via `app_Znth2` + `Znth0_cons`), contradicting `Znth i (l ++ [0]) 0 <> 0`.
  - For the `forall` at `k = i`: `app_Znth1` gives `Znth i (l ++ [0]) 0 = Znth i l 0` when `i < Zlength l`.
- **return_wit_1** (loop exit): Needed to prove `i = n` and `problem_23_spec l i`.
  - Key reasoning: If `i < n`, then `app_Znth1` gives `Znth i (l ++ [0]) 0 = Znth i l 0`, and `problem_23_pre` gives `Znth i l 0 <> 0`, contradicting `Znth i (l ++ [0]) 0 = 0`.
  - `problem_23_spec l i` unfolds to `i = Zlength l`, which follows from `i = n` and `Zlength l = n`.

## Reference examples used
- `QCP_examples/QCP_demos_LLM/chars.c` — CharArray annotation pattern with `Inv Assert`
- `QCP_examples/QCP_demos_LLM/sum.c` — loop invariant with `forall` and array predicates
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — proof tactics for entail/return VCs

## Final status
- symexec: success
- coqc deps → goal → proof_auto → proof_manual → goal_check: all pass
- No `Admitted` or extra `Axiom` in `proof_manual.v` or `deps/p023_strlen.v`
- `proof_manual.v` contains only witness theorem proofs (no helper lemmas or top-level definitions)
