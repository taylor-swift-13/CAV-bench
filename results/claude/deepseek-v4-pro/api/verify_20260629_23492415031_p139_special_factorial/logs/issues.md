# Issues

## Issue 1: Missing loop invariant
**Symptom**: Initial annotated C had no loop invariant, symexec would fail or generate unprovable VCs.

**Resolution**: Added `Inv Assert` with:
- `1 <= i && i <= n+1` (loop bounds)
- `fact == factorial(i-1)` (factorial invariant)
- `bfact == bfact_coq(i-1)` (brazilian factorial invariant)
- `n == n@pre && 1 <= n && n <= 8` (preserved precondition bounds)
- `emp` (no heap resources)

## Issue 2: Missing n bounds in invariant
**Symptom**: First invariant attempt omitted `1 <= n && n <= 8`. Safety witnesses 4-5 were unprovable because `fact * i` and `bfact * (fact * i)` overflow checks needed `i <= n <= 8` to bound the factorial values.

**Resolution**: Added explicit `1 <= n && n <= 8` to the loop invariant.

## Issue 3: Stale .vo files after symexec rerun
**Symptom**: After rerunning symexec with updated annotation, `pre_process` extracted only 5 of 7 pure hypotheses (missing `1 <= n_pre` and `n_pre <= 8`).

**Resolution**: Removed all stale .vo/.glob files and recompiled deps + goal from scratch.

## Issue 4: Proof strategy for small-domain arithmetic
**Symptom**: Safety witnesses needed to prove `factorial(i-1) * i <= INT64_MAX` for `i` in [1,8]. Direct `lia` couldn't handle factorial definitions.

**Resolution**: Used case analysis via `assert (i = 1 \/ i = 2 \/ ... \/ i = 8) by lia`, then `repeat (destruct ...); subst i; unfold factorial, factorial_fuel, bfact_coq, bfact_fuel; simpl; lia.`
