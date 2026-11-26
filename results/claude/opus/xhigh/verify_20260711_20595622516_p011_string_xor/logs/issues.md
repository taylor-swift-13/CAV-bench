# Issues — verify_20260711_20595622516_p011_string_xor

Target function: `p011_string_xor` (byte-wise string XOR/compare into a freshly
malloc'd buffer). Direct proof (no refinement/monad). Contract uses only builtin
`CharArray::full` + `Znth`/`app`/`Zlength`/`replace_Znth`; `deps/` is empty, so no
external predicate library was needed.

## Annotation

Reference examples used (read for style/patterns):
- `QCP_examples/LLM_bench/Engineering/string/search.c` (`memchr`): `CharArray::full`
  + `forall k, k<i -> P(Znth k ...)` loop invariant with `@pre` bridges. Primary template.
- `QCP_examples/QCP_demos_LLM/test_write.c`, `chars.c`: written-prefix invariant style
  for a `char` output buffer.
- Proof-tactic references: `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  and `kmp_rel_proof_manual.v` (`prop_apply *.full_Zlength`, `split_pure_spatial`,
  `Left/Right/Exists`, `dump_pre_spatial`, sublist-split rewrite pattern).

Single `Inv Assert` added before the `for` loop (contract Require/Ensure and the
original program body were left untouched; the pre-staged `/*@ 0 <= n ... */` partial
assert was kept). The invariant tracks: loop bound `0<=i<=n`, `n<=na && n<=nb`,
the min disjunction `((na<=nb && n==na)||(nb<na && n==nb))`, `@pre` bridges for the
parameters `a,b`, the `n1==na/n2==nb` local pins, the `Zlength` facts, the two input
non-zero-char facts, `Zlength out_l0 == n+1`, and the key hidden property
`forall k<i, (l1[k]==l2[k] && out_l0[k]==48) || (l1[k]!=l2[k] && out_l0[k]==49)`.
symexec succeeded on the first try and generated 8 manual obligations.

## Manual VCs (proof_manual.v) — 8 obligations, all discharged with real proofs

- `entail_wit_2_1/2_2` — loop entry from each `if (n1<n2)` branch. Chose the correct
  disjunct; `prop_apply (CharArray.full_Zlength retval)` supplies `Zlength l = n+1`.
- `entail_wit_3_1..3_4` — loop-body preservation, 2 branches x 2 min-disjuncts. Key
  reasoning: `Znth_replace_Znth_Diff` for k<i, `app_Znth1` to strip the `++[0]`
  terminator on the just-read `a[i]/b[i]`, `Znth_replace_Znth_Same` for the written cell.
- `return_wit_1/2` — after `output[n]=0`. Instantiate `out_l := sublist 0 n out_l0`;
  proved `replace_Znth n 0 out_l0 = sublist 0 n out_l0 ++ [0]` inline via
  `sublist_self`/`sublist_split`/`sublist_single`/`replace_Znth_app_r`/`replace_Znth_nothing`.

Library lemmas used (already in scope via `SimpleC.SL.SeparationLogic` / AUXLib /
listlib): `CharArray.full_Zlength`, `app_Znth1`, `Znth_replace_Znth_Same/Diff`,
`Zlength_replace_Znth`, `Znth_sublist0`, `sublist_self`, `sublist_split`,
`sublist_single`, `Zlength_sublist0`, `replace_Znth_app_r`, `replace_Znth_nothing`.
No top-level helper lemmas, definitions, `Admitted`, or extra `Axiom` were introduced;
proof_manual.v contains only the 8 witness-theorem proofs.

## Problems hit and fixes

1. `- cancel.` left the entailment `n/n1/n2 store |-- (same)` open (`cancel` cancels the
   array predicates but not the identical program-variable stores), reporting
   "bullet - not finished". Fix: use `cancel; entailer!` to close the residual `P |-- P`.
   Diagnosed with a `Show` probe under `.tmp/`.
2. In `entail_wit_2_2` the `na=nb` branch: `subst na` picked the wrong equation
   (`Zlength l1 = na`), rewriting `na -> Zlength l1` and desyncing the `n`-store so
   `cancel` could not match. Fix: `assert (Hab: nb = na) by lia. rewrite Hab in *.`
   to make everything `na`-based before choosing the second disjunct.

## Final-check

Dependency-ordered `coqc` (deps: none -> goal -> proof_auto -> proof_manual ->
goal_check) all compile with exit 0 from a clean tree; `goal_check.v` builds the
`VC_Correctness : VC_Correct` module including proof_auto + proof_manual, confirming
every VC is discharged. Temporary probe/backup files under `.tmp/` and all
`.vo/.vok/.vos/.glob/.aux` build products were removed.
