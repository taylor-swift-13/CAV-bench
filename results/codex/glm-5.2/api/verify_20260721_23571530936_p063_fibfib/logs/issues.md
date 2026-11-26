# Issues Log — p063_fibfib

## Case
- Input C: `p063_fibfib.c` (tribonacci-like FibFib sequence, sliding-window loop)
- Proof type: direct proof
- Target function: `p063_fibfib`

## Issue 1: Uninitialized temp variable `next` not tracked in loop invariant

**Symptom:** symexec fatal error: `cannot find the program variable next(335) in assertion` at the `next = a + b + c;` line.

**Root cause:** The loop invariant did not mention the temp variable `next`. QCP's separation logic requires all live local variables used in the loop body to be tracked in the `Inv Assert`. Since `next` is declared outside the loop but uninitialized, it had no store cell in the invariant context.

**Fix:** Initialized `int next = 1;` (matching the initial `c = 1`) and added `next == c` to the invariant. This is behavior-preserving: `next` is always overwritten by `next = a + b + c` before being read. The invariant `next == c` holds on first entry (both 1) and is trivially preserved (body sets `c = next`).

## Issue 2: Missing `n < 100` bound in loop invariant

**Symptom:** safety_wit_14 (loop increment overflow check `i + 1 <= INT_MAX`) was a manual VC that could not be proved — the precondition lacked `n < 100` to bound `i`.

**Root cause:** The invariant carried `n == n@pre` but not the range `0 <= n && n < 100` from the function's `Require`. Loop-body VCs only see invariant facts, not the function-level precondition.

**Fix:** Added `0 <= n && n < 100` to the `Inv Assert`. After re-running symexec, safety_wit_14 became auto-proved (trivial by `lia` with `n < 100`), leaving 8 manual VCs instead of 9.

## Issue 3: FibFib recurrence proof (Z-to-nat conversion)

**Symptom:** entail_wit_2 (loop step preservation) requires proving `fibfib(i-3) + fibfib(i-2) + fibfib(i-1) = fibfib(i)` for `i >= 3`, which is the tribonacci recurrence.

**Challenge:** `fibfib` is defined as `Z.of_nat (fibfib_nat (Z.to_nat n))`. Proving the recurrence requires converting between Z and nat, which is not automatic.

**Approach:**
1. Prove nat-level recurrence: `fibfib_nat (S (S (S n))) = fibfib_nat (S (S n)) + fibfib_nat (S n) + fibfib_nat n` by `reflexivity` (definitional equality via the `Fixpoint` match).
2. Convert `Z.to_nat i`, `Z.to_nat (i-1)`, `Z.to_nat (i-2)` to `S (S (S (Z.to_nat (i-3))))`, etc. using `Z2Nat.inj_add` and `f_equal` (to avoid `replace` rewriting `i` on both sides).
3. Apply the nat recurrence, then `Nat2Z.inj_add` to lift back to Z.
4. Use `lia` to finish (treating `fibfib(k)` terms as opaque atoms with the recurrence as a linear hypothesis).

**Key subtlety:** `n + 3 ≠ S (S (S n))` by `reflexivity` in Coq (Nat.add matches on first argument). Used `replace (Z.to_nat k)%nat with k%nat by reflexivity` then `lia` to handle the nat addition.

## Final status

All 8 manual VCs proved with real proof work:
- safety_wit_12, 13: overflow checks via `fibfib_step_int_range` instantiation + substitution
- entail_wit_1: auto-proved by `pre_process` (base cases by computation)
- entail_wit_2: loop step with fibfib recurrence
- return_wit_1: loop exit (`i = n+1` => `c = fibfib(n)`)
- return_wit_2, 3, 4: base case returns (`fibfib(0)=0`, `fibfib(1)=0`, `fibfib(2)=1` by `simpl`)

No Admitted or extra Axiom in `*_proof_manual.v`. Full dependency-ordered coqc compilation passes.

Final Result: Success
