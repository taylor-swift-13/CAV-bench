# Issues encountered during verification

## Workflow
- Added a single loop invariant (`Inv`) annotation for the `for` loop in `p063_fibfib`.
- Loop invariant captures: `3 <= i <= n+1` and `a == fibfib(i-3)`, `b == fibfib(i-2)`, `c == fibfib(i-1)`, plus carries `problem_63_pre(n)` and `fibfib_step_int_range(n)` from precondition.
- `symexec` succeeded on first attempt with the invariant. Manual obligations were limited to `proof_manual.v`.

## Issue 1: `|->_` in entail post-condition
- Goal in `p063_fibfib_entail_wit_2` had `next # Int |-> (a+b+c)` on the LHS and `next # Int |->_` on the RHS.
- Plain `cancel` did not match the wildcard.
- Resolution: `sep_apply store_int_undef_store_int.` (from `SeparationLogic/StoreAux.v`) converts the LHS to the undef form before `cancel`. Pattern referenced from `SeparationLogic/examples/QCP_demos_LLM/sll_insert_sort_proof_manual.v` (use of `|->_` and `store_ptr_undef_store_ptr`).

## Issue 2: pure-only post-condition (safety witnesses 11, 12)
- After `pre_process`, the goal was `<spatial> |-- “P1” && “P2”`.
- `split_pures` yielded subgoals each with full spatial on the LHS, so spatial needed to be dropped before applying `lia`.
- Resolution: chain `split_pures; dump_pre_spatial; ...` to drop spatial frame, then use `fibfib_step_int_range` applied at `i`.

## Issue 3: rewriting `fibfib (i+1-1)` to `fibfib i`
- For `entail_wit_2` we needed `a + b + c = fibfib (i+1-1)`.
- Solved with `replace (i+1-1) with i by lia.` followed by `rewrite (fibfib_step i ltac:(lia))` and `lia`.

## Referenced examples
- `QCP_examples/LLM_bench/Algorithms/house_robber/house_robber.c` and proof manual (DP loop invariant pattern).
- `QCP_examples/LLM_bench/Algorithms/maximum_subarray/maximum_subarray.c` and proof manual (loop invariant + pure obligations pattern).
- `SeparationLogic/examples/QCP_demos_LLM/sll_insert_sort_proof_manual.v` (for `|->_` cancellation idioms).

## Final state
- All target `.v` files compile in the required dependency order:
  deps -> goal -> proof_auto -> proof_manual -> goal_check.
- `Print Assumptions` on the manual lemmas yields only the standard QCP base axioms (`functional_extensionality_dep`, `eval_addr_expr`); no `Admitted` or new axioms.
