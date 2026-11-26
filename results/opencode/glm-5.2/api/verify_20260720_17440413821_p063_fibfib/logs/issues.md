# Issues Log — p063_fibfib

## Case
- Input C: `p063_fibfib.c` (FibFib / Tribonacci sequence, iterative)
- Target function: `p063_fibfib`
- Proof type: direct proof
- Contract: `problem_63_spec(n, __return)` with `fibfib_step_int_range(n)` overflow precondition

## Issue 1: Uninitialized `next` variable in loop invariant

**Symptom:** symexec error `cannot find the program variable next(335) in assertion` at `return c;` line.

**Root cause:** The local variable `int next;` is declared but not initialized. When the loop invariant tracks it via `exists next_val, next == next_val`, symexec generates an `undef_store_int` for `next` on the left side of the loop-entry entailment VC, but the invariant expects a `store_int` (defined value). The entailment `undef_store_int x |-- EX v, store_int x v` is not provable with the QCP framework's one-directional `mstore_mstore_noninit` axiom.

**Fix:** Changed `int next;` to `int next = 0;`. This preserves the program's observable behavior because `next` is always assigned (`next = a + b + c;`) before being read. All QCP demo examples initialize local variables before use.

## Issue 2: `fibfib` recursion lemma for loop preservation VC

**Symptom:** The loop preservation entailment (`entail_wit_2`) requires proving `(a+b)+c = fibfib(i)` given `a = fibfib(i-3)`, `b = fibfib(i-2)`, `c = fibfib(i-1)`.

**Root cause:** The `fibfib` function is defined as `Z.of_nat (fibfib_nat (Z.to_nat n))`, and the recursive case `fibfib_nat (S(S(S n'''))) = fibfib_nat n' + fibfib_nat n'' + fibfib_nat n'''` requires unfolding Z/nat conversions.

**Fix:** Proved inline using:
1. `remember (i-3) as m` to avoid circular replacement
2. `Z.succ` rewriting with `Z2Nat.inj_succ` to convert `Z.to_nat` of `i`, `i-1`, `i-2` to `S` forms
3. `simpl` to unfold `fibfib_nat` for the `S(S(S _))` case
4. `Nat2Z.inj_add` to distribute `Z.of_nat` over nat addition
5. `lia` to close the arithmetic goal

## Issue 3: Syntactic mismatch in entail_wit_2 goals

**Symptom:** Goal has `b = fibfib (i + 1 - 3)` but hypothesis is `b = fibfib (i - 2)`.

**Fix:** Used `replace (i + 1 - 3) with (i - 2) by lia` before `exact H7`. Similarly for `i + 1 - 2` → `i - 1` and `i + 1 - 1` → `i`.

## Issue 4: entail_wit_1 auto-proved by pre_process

**Symptom:** After initializing `next = 0`, the loop-entry entailment (`entail_wit_1`) became simple enough (`emp |-- emp` with pure facts) that `pre_process`'s `entailer!` fully solved it.

**Fix:** Used `pre_process. Qed.` for `entail_wit_1`.

## Summary of manual VCs proved

| VC | Description | Proof approach |
|---|---|---|
| safety_wit_12 | overflow of (a+b)+c | `fibfib_step_int_range` applied to loop index `i` |
| safety_wit_13 | overflow of a+b | Same lemma, first conjunct |
| entail_wit_1 | loop entry | Auto-proved by `pre_process` |
| entail_wit_2 | loop preservation | `fibfib` recursion lemma (Z/nat conversion + `Nat2Z.inj_add`) |
| return_wit_1 | loop exit (n>=3) | `i = n_pre + 1` from exit condition, then `c = fibfib(n_pre)` |
| return_wit_2 | early return n=2 | `fibfib 2 = 1` by computation |
| return_wit_3 | early return n=1 | `fibfib 1 = 0` by computation |
| return_wit_4 | early return n=0 | `fibfib 0 = 0` by computation |

## Reference examples used
- `QCP_examples/QCP_demos_LLM/sum.c` — loop invariant pattern, `pre_process`/`split_pures`/`dump_pre_spatial` tactic usage
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — proof structure for safety/entail/return VCs
- `SeparationLogic/SeparationLogic/CommonAssertion.v` — tactic definitions (`pre_process`, `entailer!`, `Intros_p`, etc.)
- `SeparationLogic/SeparationLogic/StoreAux.v` — `store_int_undef_store_int` lemma

Final Result: Success
