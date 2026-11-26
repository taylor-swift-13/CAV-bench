# Issues — verify_20260712_0315541209_p026_remove_duplicates

Target function: `p026_remove_duplicates` (remove all elements occurring more than once, order-preserving).
Approach: refinement — the staged `deps/p026_remove_duplicates.v` already provides the intended
loop predicates `remove_duplicates_first_loop` / `remove_duplicates_second_loop` (in terms of the
algorithmic fixpoints `seen_values`, `duplicate_values`, `filter_not_in`). These were used as loop
invariants; all functional correctness was concentrated into a single pure lemma
`problem_26_spec_final : problem_26_spec input (filter_not_in (duplicate_values [] [] input) input)`.

## 1. symexec: "Lack of assertions in some paths for the loop"
- Phenomenon: `linux-binary/symexec` fatal error at `contains` loop (`:61`) — the `contains` loop and
  the two loops in `p026_remove_duplicates` had no loop invariants.
- Fix: added three `/*@ Inv Assert ... */` blocks (annotation only; executable code and the staged
  Require/Ensure contracts untouched):
  - `contains` loop: carries `list_not_contains(x, sublist(0,i,l))` + `IntArray::seg(a,0,n,l)`.
  - first main loop: `remove_duplicates_first_loop(input_l, i, has1_l, has2_l)` + full heap
    (out struct fields, `IntArray::full(numbers)`, `undef_full(data)`, seg/undef_seg for has1/has2).
  - second main loop: adds `remove_duplicates_second_loop(input_l, has2_l, i, output_l)` and the
    growing `seg(data,0,output_size,output_l)*undef_seg(...)`.

## 2. Unprovable `_pure` side-conditions for `contains`/`free` calls
- Phenomenon: `partial_solve_wit_{6,7,11,13,14}_pure` require `has_size < INT_MAX` /
  `numbers_size_pre < INT_MAX`, but my first invariants dropped the `< INT_MAX` bound.
- Fix: added `numbers_size@pre < INT_MAX` to both main-loop invariants and re-ran symexec.
  `has_size <= i/numbers_size < INT_MAX` then discharges via `lia`; `0 <= has_size` via `Zlength_nonneg`.

## 3. Manual VC set (17) and how each was discharged
- contains: `entail_wit_1/2`, `return_wit_1/2` — sublist snoc/`sublist0_full`/`Znth_In_Z`, `Left`/`Right`.
- p026: `entail_wit_1` (init, undef_full→seg∅+undef_seg via `IntArray.undef_full_split_to_undef_seg`,
  `undef_seg_empty`, `seg_empty`), `entail_wit_6_{1,2,3}` (first-loop step lemmas), `entail_wit_7`
  (loop→loop transition + `rdsl_init`), `entail_wit_8_{1,2}` (second-loop step lemmas),
  `return_wit_1` (`problem_26_spec_final_gen`), and the five `_pure` conditions.
- Pure loop-step lemmas (`rdfl_step_dup/new/skip`, `rdsl_step_keep/skip`, `rdfl_init`, `rdsl_init`,
  `rdfl_at_full`, `rdsl_at_full`) were developed/verified standalone first, then witnesses just apply them.

## 4. Coq proof gotchas actually hit (all resolved)
- `subst a` on rev_ind/induction variables → "Cannot find any non-recursive equality"; replaced with
  `rewrite`/`congruence`/explicit hyps.
- `simpl ((a::l1)++l2)` over-reduced the `dv_pair` fixpoint → used `change ... with ...` + the
  definitional cons-equations (`*_cons` lemmas) instead of `simpl`.
- Section default value `d` is the FIRST explicit argument of `Znth_cons`/`sublist_single` after
  section closing → `(Znth_cons (i+1))` misbinds; used plain `rewrite Znth_cons`, and `erewrite
  sublist_single` (so `reflexivity` resolves the unconstrained default).
- `repeat split` closes reflexive `Znth 0 (x::_) 0 = Znth 0 (y::_) 0` goals via `eq_refl` (both reduce
  to head); adjusted goal selectors accordingly.
- `entailer!` on the append-witnesses leaves an extra `has_size+1 = Zlength(l ++ [c])` goal →
  discharged with `Zlength_app_cons; lia`.
- Loop-exit invariant hyp uses the counter `i` while the postcondition uses `numbers_size_pre`
  (equal at exit) → bridged with `replace numbers_size_pre with i by lia` in `entail_wit_7`, and via
  `replace ?n/?k with (Zlength input_l) by lia` in `return_wit_1`.

## 5. Reference examples read (case-specific)
- Annotation/loop-invariant style: `QCP_examples/QCP_demos_LLM/sum.c`, `majorityElement.c`,
  `QCP_examples/LLM_bench/Algorithms/LongestIncreasingSubsequence/LongestIncreasingSubsequence.c`.
- Proof tactics/memory lemmas: `SeparationLogic/examples/.../LongestIncreasingSubsequence_proof_manual.v`
  (undef_full split / seg_empty pattern), `SeparationLogic/examples/QCP_demos_LLM/sll_insert_sort_proof_manual.v`
  (`Left`/`Right`).
- Predicate/lemma sources: `QCP_examples/QCP_demos_LLM/int_array_def.h`,
  `SeparationLogic/SeparationLogic/ArrayLibCore.v`, `SeparationLogic/listlib/{Base/Positional.v,General/Length.v}`.

## Result
All annotation, symexec, and the dependency-ordered final-check
(`deps -> goal -> proof_auto -> proof_manual -> goal_check`) pass. `proof_manual.v` contains no
`Admitted`/`admit`/extra `Axiom`; every manual obligation is discharged by real proof work.
