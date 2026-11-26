# Issues Log — p139_special_factorial

## Case Summary
- **Case**: p139_special_factorial (Brazilian factorial)
- **Input C**: verify_20260626_05331031826_p139_special_factorial.c
- **Target function**: p139_special_factorial
- **Spec**: `problem_139_spec(n, r) := r = bfact_coq n` where `bfact_coq` is the Brazilian factorial (product of factorials 1! * 2! * ... * n!)

## Annotation Work
The original C had only the function-level `Require`/`Ensure` contract but no loop invariant. The program computes:
```c
long long fact=1, bfact=1;
for (i=1; i<=n; i++) { fact=fact*i; bfact=bfact*fact; }
return bfact;
```

Added the loop invariant:
```c
/*@ Inv Assert
    1 <= n && n <= 8 &&
    n == n@pre &&
    problem_139_pre(n) &&
    1 <= i && i <= n + 1 &&
    fact == factorial(i - 1) &&
    bfact == bfact_coq(i - 1)
*/
```

Key insight: at loop head with counter `i` (1 <= i <= n+1), `fact` holds `factorial(i-1)` and `bfact` holds `bfact_coq(i-1)`. On exit (i = n+1), `bfact = bfact_coq(n)`, satisfying the Ensure.

Reference examples consulted:
- `QCP_examples/QCP_demos_LLM/simple_arith/add.c` (slow_add invariant pattern with emp)
- `QCP_examples/QCP_demos_LLM/sum.c` (loop invariant with extern Coq functions)
- `QCP_examples/QCP_demos_LLM/majorityElement.c` (predicate-first annotation style)

## Symexec
Symexec ran successfully on the first attempt after adding the invariant. Generated 5 manual proof obligations:
- safety_wit_4: overflow check for `fact * i` (int64)
- safety_wit_5: overflow check for `bfact * (fact * i)` (int64)
- entail_wit_1: loop initialization (solved automatically by `pre_process`)
- entail_wit_2: loop preservation (required step lemmas)
- return_wit_1: loop exit / postcondition

## Proof Work
All 5 manual obligations discharged with real proofs. No Admitted, no extra Axiom.

Helper lemmas proved in proof_manual.v:
1. `factorial_step`: `forall i, 1 <= i -> factorial(i-1) * i = factorial(i)` — unfolds `factorial_fuel` definition and uses `Z2Nat.inj_add` to relate `Z.to_nat i` and `Z.to_nat (i-1)`.
2. `bfact_coq_step`: `forall i, 1 <= i -> bfact_coq(i-1) * factorial(i) = bfact_coq(i)` — similar approach, unfolds `bfact_fuel` definition.
3. `factorial_bound`: `forall n, 0 <= n <= 7 -> 1 <= factorial n <= 5040` — case analysis on n=0..7, computing each value.
4. `bfact_coq_bound`: `forall n, 0 <= n <= 7 -> 1 <= bfact_coq n <= 125411328000` — case analysis on n=0..7.

Proof tactics used: `pre_process`, `entailer!`, `nia` (nonlinear arithmetic for overflow bounds), `lia`, `ring`, `Z2Nat.inj_add`, `Z.leb_nle`.

## Issues Encountered
1. `lia` cannot handle nonlinear multiplication — resolved by using `nia` for safety witnesses.
2. For safety_wit_5 (triple product), needed intermediate bound assertion `factorial(i-1) * i <= 40320` before `nia` could handle the full bound.
3. `entail_wit_1` was solved entirely by `pre_process` (QCP's built-in tactic handles initialization with computable base cases `factorial(0)=1`, `bfact_coq(0)=1`).

## Final Status
- All manual proof obligations discharged (no Admitted)
- goal_check.v compiles successfully
- run_audit.sh reports SUCCESS
- Contract and executable C preserved
