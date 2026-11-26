# Issues Log — p055_fib

## Case Summary
- **Case**: p055_fib (Fibonacci with rolling variables, 1-indexed)
- **Proof type**: direct proof
- **Target function**: `p055_fib`

## Issue 1: Uninitialized local variable `c` in loop
- **Symptom**: symexec error `cannot find the program variable c(332) in assertion` at `c = a + b;` inside the loop body.
- **Root cause**: `c` was declared but not initialized before the loop. The `Inv Assert` did not mention `c`, so QCP had no store slot for it at the loop head. When the loop body assigned `c = a + b`, QCP could not find the program variable.
- **Fix**: Added `c = 0;` initialization before the loop and included `INT_MIN <= c && c <= INT_MAX` in the loop invariant. This is a harmless initialization — `c` is always assigned `a + b` before being read in the loop body, so the program's observable behavior is unchanged.
- **Reference**: `.agents/skills/annotation-filling/docs/qcp-resource-reclaim-errors.md`

## Issue 2: Coq lemma name discovery
- **Symptom**: `Z.of_nat_add` and `Z2nat.inj_add` not found in Coq 8.20.1.
- **Root cause**: Coq 8.20 uses different naming conventions for Z/nat conversion lemmas.
- **Fix**: Used `Search` to find correct names: `Nat2Z.inj_add` (nat→Z addition), `Z2Nat.id` (Z.of_nat ∘ Z.to_nat = id for z≥0), `Z2Nat.inj_add` (Z→nat addition for non-negative operands).

## Manual VC Proofs

### safety_wit_5 (overflow check for `c = a + b`)
- **VC**: Given `a = fib_seq(i-2)`, `b = fib_seq(i-1)`, `2 <= i <= n_pre`, `fib_step_int_range n_pre`, prove `INT_MIN <= a + b <= INT_MAX`.
- **Proof**: Instantiate `fib_step_int_range n_pre` at `i` (with `2 <= i /\ i <= n_pre`), rewrite `a` and `b` to `fib_seq(i-2)` and `fib_seq(i-1)`, then `lia`.

### entail_wit_1 (loop entry)
- **VC**: Precondition implies invariant after initialization (a=0, b=1, c=0, i=2).
- **Proof**: `pre_process` alone discharges all subgoals (trivial arithmetic + `fib_seq(0)=0`, `fib_seq(1)=1` by computation).

### entail_wit_2 (loop step / preservation)
- **VC**: Invariant + loop condition implies invariant after body (c=a+b, a=b, b=c, i++).
- **Key challenge**: Prove `fib_seq(i) = fib_seq(i-2) + fib_seq(i-1)` (Fibonacci recurrence) for `i >= 2`.
- **Proof**: Unfold `fib_seq = Z.of_nat ∘ fib ∘ Z.to_nat`. Use `Z2Nat.inj_add` to establish `Z.to_nat i = S(S(Z.to_nat(i-2)))` and `Z.to_nat(i-1) = S(Z.to_nat(i-2))`. Then `simpl` unfolds `fib(S(S n)) = fib n + fib(S n)` by definition. Overflow bounds from `fib_step_int_range` as in safety_wit_5.

### return_wit_1 (loop exit / postcondition)
- **VC**: Invariant + `i > n_pre` implies `problem_55_spec n_pre b` (i.e., `0 <= n_pre /\ b = fib_seq n_pre`).
- **Proof**: From `i > n_pre` and `i <= n_pre + 1`, deduce `i = n_pre + 1`, so `i - 1 = n_pre` and `b = fib_seq(i-1) = fib_seq(n_pre)`. `0 <= n_pre` from `1 <= n_pre`.

## Final Status
- All 4 manual VCs genuinely proven (no Admitted, no Axiom).
- `proof_auto.v` has tool-generated `Admitted` for trivial safety witnesses (safety_wit_1–4,6); left unmodified per rules.
- Full compilation sequence (deps → goal → proof_auto → proof_manual → goal_check) passes.
- No temporary files remaining.

Final Result: Success
