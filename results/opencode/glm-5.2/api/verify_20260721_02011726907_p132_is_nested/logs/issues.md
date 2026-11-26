# Issues Log — p132_is_nested

## Case
- **C file**: `QCP_examples/CAV/verify_20260721_02011726907_p132_is_nested/verify_20260721_02011726907_p132_is_nested.c`
- **Target function**: `p132_is_nested`
- **Proof type**: direct proof
- **Coq**: 8.20.1 (opam switch qcp-8.20)

## Problem summary
The C program implements a bracket-nesting DFA (states 0→1→2→3→4) that detects
whether the input string contains `[[]]` as a subsequence. The staged contract
spec (`deps/p132_is_nested.v`) defines `subseq_state_prefix`/`subseq_state_list`
mirroring the DFA fold, and `problem_132_spec` as the iff between `bool_of output`
and `subseq_state_list 0 l = 4`.

The C file had **no loop invariant** on the `for` loop, so symexec could not
generate provable VCs.

## Annotation work
1. Added `Inv Assert` before the `for` loop with:
   - `state == subseq_state_prefix(i, l)` — core DFA-state correspondence
   - `0 <= state && state <= 4` — state range (needed for the state=4 branch
     where `state <> 0,1,2,3` must imply `state = 4`)
   - standard bounds, memory, and preserved pre-condition facts
2. Re-ran symexec; it generated 12 manual VCs (1 init + 9 preservation + 2 return).

## Helper lemmas (common_case_formal_lib)
Created `p132_is_nested_lib.v` with 6 proved lemmas:
- `subseq_state_list_app` — fold over `++`
- `subseq_state_list_singleton` — fold over `[c]`
- `firstn_step_decompose` — `firstn (S n) l = firstn n l ++ [nth n l 0]`
- `subseq_state_prefix_zero` — `subseq_state_prefix 0 l = 0`
- `subseq_state_prefix_step` — the key step lemma:
  `subseq_state_prefix (i+1) l = subseq_step (subseq_state_prefix i l) (Znth i l 0)`
- `subseq_state_prefix_Zlength` — `subseq_state_prefix (Zlength l) l = subseq_state_list 0 l`

## Proof approach
- **entail_wit_1** (init): `subseq_state_prefix 0 l` is definitionally `0`, solved
  by `auto` (reflexivity).
- **entail_wit_2_1..2_9** (preservation): convert `Znth i (l++[0]) 0` to
  `Znth i l 0` via `app_Znth1`, apply `subseq_state_prefix_step`, substitute
  `state = subseq_state_prefix i l` and the state value, then evaluate
  `subseq_step` by `cbn` (for `=` cases) or `destruct (Z.eqb …)` (for `≠` cases).
  For `entail_wit_2_9` (state=4), derive `state = 4` by `lia` from range and
  negations, then `cbn` evaluates `subseq_step 4 c = 4`.
- **return_wit_1/2** (post-loop): derive `i = Zlength l` by `lia`, use
  `subseq_state_prefix_Zlength` to connect `state` to `subseq_state_list 0 l`,
  then discharge the `problem_132_spec` iff.

## Key debugging issues
1. **`try` does not revert state**: `try (dump_pre_spatial; lia)` leaves the goal
   as a pure proposition (not an entailment) when `lia` fails. Fixed by calling
   `dump_pre_spatial` on all goals first via `;` chain.
2. **`subst` picks wrong hypothesis**: for entail_wit_2_9, `subst state` used
   `state = subseq_state_prefix i l` instead of `state = 4`. Fixed with
   `rewrite Hst4 in *` instead of `subst st`.
3. **`rewrite Hpre in Hfour` direction**: `Hfour` contains
   `subseq_state_list 0 l`, not `state`; needed `rewrite <- Hpre in Hfour`.
4. **`discriminate Hfour` vs `contradiction`**: after `apply Hne4 in Hfour`
   gives `Hfour : False`, `discriminate` fails but `contradiction` works.

## Examples referenced
- `QCP_demos_LLM/chars.c` + `chars_proof_manual.v` — CharArray cancel pattern
- `QCP_demos_LLM/sum.c` + `sum_proof_manual.v` — loop invariant structure
- `QCP_demos_LLM/kmp_rel.c` + `kmp_rel_proof_manual.v` — lib import, `app_Znth1`
- `QCP_demos_LLM/majorityElement_proof_manual.v` — `cancel` and `split_pures` pattern

## Final result
All 12 manual VCs discharged with real proofs. `goal_check.v` compiles.
No `Admitted` or extra `Axiom` in `proof_manual.v` or `p132_is_nested_lib.v`.
