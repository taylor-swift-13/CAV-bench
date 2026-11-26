# Issues Log — p150_x_or_y

## Case
Verify `p150_x_or_y(n, x, y)`: returns `x` if `n` is prime, else `y`.
Contract `problem_150_spec(n,x,y,r) := (prime n -> r = x) /\ (~ prime n -> r = y)`
(defined in deps `p150_x_or_y.v` using `Coq.ZArith.Znumtheory.prime`). Contract
and original C implementation are preserved unchanged.

## Annotation design (predicate-first)
No arrays/heap; the program is a trial-division primality test. The "hidden
property" the loop maintains is a divisibility-range predicate over the checked
prefix `[2, i)`:
- `isp == 1 => forall d, 2 <= d < i -> n % d <> 0`  (no divisor found so far)
- `isp == 0 => exists d, 2 <= d < n /\ d < i /\ n % d == 0` (a proper divisor found)

The loop-exit condition `i > n / i` yields `i*i > n` (i.e. checked past sqrt(n)).
Two `Assert`s before the returns carry `prime n` / `~ prime n` plus
`problem_150_spec`, so the heavy number-theory obligations land in manual
witnesses `entail_wit_5` (prime) and `entail_wit_6` (~prime), while the return
witnesses become trivial. This mirrors the predicate-first guideline (express
the runtime property as a predicate, not a Rocq re-implementation of the loop).

## Issues encountered and resolution

1. **symexec: "Lack of assertions in some paths for the loop"** — bare C had no
   loop invariant. Fixed by adding the `Inv Assert` above.

2. **Annotation grammar: `->` rejected.** First invariant draft used
   `(isp == 1 -> ...)`. QCP parses `->` as the C member-access arrow, not
   implication. Switched to `=>` for implication (consistent with
   `QCP_demos_LLM/search.c`, `sum.c`). Used `n % d` (-> `Z.rem`) and `n / i`
   (-> `Z.quot`) rather than `Z.divide`, matching QCP's C-semantics notations.

3. **Audit "executable C changed".** First Assert placement wrapped the return
   in braces (`if (isp) { Assert; return x; }`), which changed the stripped
   executable. Replaced with inline annotation `if (isp) /*@ Assert */ return x;`
   and `/*@ Assert */ return y;` so the comment-stripped C is byte-identical to
   the original. Re-ran symexec; generated goal.v is identical to the braced
   version.

4. **Ltac referencing out-of-scope names.** A global `Ltac setup_div` using
   literal `i`/`n_pre` failed to elaborate. Rewrote with pattern variables
   `?x`/`?n` in `match goal`.

5. **Witness destructuring arity.** The existentially-quantified divisor in the
   invariant is a 4-conjunct tuple `(((2<=d/\d<n)/\d<i)/\n%d=0)`; initial
   3-name intro patterns failed. Fixed to `[d [[[Ha1 Ha2] Ha3] Hc]]`.

6. **Variable vs literal `isp` in post-condition.** When `isp` is reassigned
   (`isp=0`), the post pure is the literal `0 = 0` (reflexivity); when `isp` is
   unchanged, the post pure is the proposition `isp = 0`/`isp = 1` (proved by
   `exact H11`). The vacuous implications `(isp=1)->...` on the isp=0 path need
   `exfalso; lia` (not `discriminate`, since `isp` is a variable). Fixed
   `entail_wit_2_3` / `entail_wit_2_4`.

7. **`Z.lt_ge_dec` / `Z.le_ge_dec` not in scope.** Replaced decision-procedure
   case splits with `assert (d < i \/ d = i) by lia; destruct`.

8. **`Z.sqrt_le_square` / `Z.sqrt_lt_square` need explicit `a b` arguments**
   plus `0 <= b` (not `0 < b`). Fixed argument lists.

9. **`proj1` vs `proj2` of `Z.rem_divide`.** `Z.rem_divide a b : a%b = 0 <->
   (b|a)`. `proj1` gives `rem=0 -> divide` (used in `entail_wit_6` to obtain a
   divisor); `proj2` gives `divide -> rem=0` (used in `entail_wit_5` to obtain
   `rem = 0` from the invariant's `divide` witness).

## Key number-theory proofs (all inside `proof_manual.v`, no helper definitions)
- `entail_wit_5` (prime n): from `forall d, 2<=d<i -> n%d<>0` and `i*i > n`,
  prove `prime n`. sqrt argument: any proper divisor `d` of `n` (with quotient
  `q`) has `min(d,q)^2 <= n`, so `min(d,q) <= Z.sqrt n < i`, giving a divisor in
  `[2,i)` — contradiction. Then `prime_dec` + `not_prime_divide` close it.
- `entail_wit_6` (~prime n): from the found divisor `2 <= d0 < n` with `d0 | n`,
  `prime_divisors` forces `d0 in {-1,1,n,-n}`, all excluded by `2 <= d0 < n`.

## Reference cases consulted
- `QCP_examples/QCP_demos_LLM/sum.c`, `search.c` — `forall`/`exists` annotation
  syntax, `=>` implication.
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/exgcd_proof_manual.v` —
  `Z.quot`/`Z.rem`/`Z.divide` tactics (`Z.quot_rem`, `Z.quot_pos`,
  `Z.quot_le_upper_bound`, `Z.rem_bound_pos`).
- Sibling CAV workspace `verify_20260625_14501722689_p150_x_or_y` (prior
  attempt, all `Admitted`) — annotation structure and witness shape reference.

## Final state
- `proof_manual.v`: 11 lemmas, all `Qed`, NO `Admitted`/`Axiom`/helper
  definitions.
- `run_audit.sh` final-check sequence (source integrity + symexec + deps -> goal
  -> proof_auto -> proof_manual -> goal_check): `[audit] SUCCESS`.
