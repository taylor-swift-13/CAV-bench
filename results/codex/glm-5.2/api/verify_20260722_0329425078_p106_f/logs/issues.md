# Issues — p106_f

## Case
p106_f: fill array where element at 1-indexed position i is factorial(i) if i even,
triangular(i) if i odd. Direct proof mode.

## Annotation
Annotation with loop invariant was already in place from prior agent work.
Loop invariant tracks:
- s == triangular(i), p == factorial(i)
- l_prefix == sublist(0, i, f_seq(n))
- IntArray::seg / IntArray::undef_seg for partial fill
- n == n0 bridge (needed for return_wit_1 output_size = n0)
Symexec had already succeeded. No annotation changes needed this session.

## Manual VCs (6 total)
1. safety_wit_4 — overflow check s + (i+1)
2. safety_wit_7 — overflow check p * (i+1)
3. entail_wit_1 — loop init (undef_full -> seg + undef_seg)
4. entail_wit_2_1 — loop step even branch (factorial, sublist extension)
5. entail_wit_2_2 — loop step odd branch (triangular, sublist extension)
6. return_wit_1 — loop exit to postcondition (seg -> full)

## Issue 1: Z.even vs Z.eqb / Zeq_bool mismatch (entail_wit_2_1, entail_wit_2_2)
**Symptom:** `apply (proj2 (Z.eqb_eq ...))` failed to unify `Z.eqb` with `Zeq_bool`.
**Root cause:** `Zeven_mod` rewrites `Z.even a` to `Zeq_bool (a mod 2) 0`, but `Z.eqb`
(notation `=?`) is a different definition from `Zeq_bool`. They are not definitionally
equal, so `Z.eqb_eq` cannot be applied to a `Zeq_bool` goal.
**Fix:** Used `Zeq_bool_eq` (direct implication, not iff) for the odd-branch destruct,
and `reflexivity` after rewriting for the even branch.

## Issue 2: C `%` is Z.rem, not Z.modulo (entail_wit_2_1, entail_wit_2_2)
**Symptom:** `rewrite Zeven_mod, H` failed: "Found no subterm matching (i + 1) % 2".
**Root cause:** QCP translates C's `%` operator to `Z.rem`, while `Zeven_mod` produces
`Z.modulo`. These are different functions; they only coincide for non-negative operands.
**Fix:** Used lemma `Z.rem_mod_nonneg : forall a b, 0 <= a -> 0 < b -> Z.rem a b = a mod b`
to bridge `Z.rem (i+1) 2` to `(i+1) mod 2` (with `0 <= i` from invariant, so `0 <= i+1`).
Proof pattern:
```
rewrite Zeven_mod. rewrite <- (Z.rem_mod_nonneg (i+1) 2) by lia. rewrite H. reflexivity.
```
Key lemma discovery: `Search Z.rem Z.modulo` found `Z.rem_mod_nonneg`.

## Issue 3: p vs factorial i / s vs triangular i in final reflexivity (entail_wit_2_1/2_2)
**Symptom:** After proving `f_elem(i+1) = factorial(i+1)` (even) or `triangular(i+1)` (odd)
and unfolding the recursion, the goal had `factorial i * (i+1)` vs `p * (i+1)` (or
`triangular i + (i+1)` vs `s + (i+1)`).
**Fix:** Added `match goal with H : p = factorial i |- _ => rewrite H end` (even branch)
and `match goal with H : s = triangular i |- _ => rewrite H end` (odd branch) before
the final `reflexivity`.

## Issue 4: return_wit_1 spatial — entailer! couldn't match l_prefix and address (return_wit_1)
**Symptom:** `entailer!` left the spatial goal unfinished (bullet not finished error).
**Root cause:** After `sep_apply (IntArray.seg_to_full ...)`, the LHS had
`full (data_2 + 0 * sizeof(INT)) (n0 - 0) l_prefix` but RHS had
`full data_2 n0 (sublist 0 n0 (f_seq n0))`. Three mismatches: address, size, and list.
**Fix:** Followed the pattern from `QCP_demos_LLM/array_cases_proof_manual.v` (line 219):
```
match goal with H : l_prefix = sublist 0 n0 (f_seq n0) |- _ => rewrite H end.
replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
rewrite Z.sub_0_r.
entailer!.
```

## Issue 5: return_wit_1 pure — assumption / sublist_self symmetry (return_wit_1)
**Symptom:** `assumption` failed ("No such assumption"); `sublist_self by assumption` failed.
**Root cause:** After `rewrite Zlength_sublist0`, goal became `n0 = n0` (not matching any
hypothesis). For `sublist_self`, side condition `n0 = Zlength(f_seq n0)` didn't match
`Hflen : Zlength(f_seq n0) = n0` (wrong direction for `assumption`).
**Fix:** Changed `assumption` to `reflexivity`; changed `sublist_self by assumption` to
`sublist_self by lia` (lia handles symmetry).

## Reference examples used
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v` — seg_to_full + replace + Z.sub_0_r + cancel pattern for return/loop-exit spatial goals.
- `deps/p106_f.v` — triangular/factorial/f_elem/f_seq/f_seq_int_range definitions.
