# Issues — p024_largest_divisor

## Case summary
`largest_divisor(n)` returns the largest proper divisor of `n` (`< n`). It scans
`i = 2..sqrt(n)`; on the first `i | n` it returns `n/i` (the largest proper
divisor = n / smallest-prime-factor); if none is found it returns `1` (n prime).

Contract (from staged deps `p024_largest_divisor.v`, read-only):
`problem_24_spec(input,output) := input mod output = 0 /\ output < input /\
(forall i, 0<i /\ i<input -> input mod i = 0 -> i <= output)` over `nat`
(`_z` variants wrap with `Z.to_nat`).

Loop invariant (given, unchanged): `2<=i /\ i<=46340 /\ (forall k, 2<=k /\ k<i -> n%k<>0)`.
QCP additionally propagates the `@pre` pure facts (`problem_24_pre_z n`, `2<=n`,
`n<=2147395600`) into every loop VC automatically, so they did not need to be
restated in the invariant.

## Workflow
- symexec on the given annotated C succeeded unchanged (no annotation edits were
  needed; the staged contract + invariant are sufficient). C program/contract
  preserved verbatim.
- Manual obligations left by QCP in `p024_largest_divisor_proof_manual.v`:
  `safety_wit_2`, `entail_wit_2`, `return_wit_1`, `return_wit_2`.
  (`proof_auto.v` holds the trivial safety/entail VCs as QCP-generated output and
  was not touched, per instructions.)

## Issue 1 — Z.rem (`%`) vs nat `mod` bridge
- Symptom: hypotheses use `%` = `Z.rem` (IntLib notation) and `÷` = `Z.quot`,
  while the spec `problem_24_spec` is stated with `nat` `mod`.
- Resolution: bridged with library lemmas
  `Z.rem_divide` (`b<>0 -> (a%b=0 <-> (b|a))`),
  `Z.quot_exact` (`b<>0 -> (a = b*(a÷b) <-> a%b=0)`),
  `Z.rem_mul` (`b<>0 -> (a*b)%b=0`),
  and nat<->Z transfer `Nat.Div0.mod_divides`, `Nat2Z.inj_mul`, `Z2Nat.inj_mul`,
  `Z2Nat.id`, `Nat.mod_1_r`. `lia`/`nia` (with zify) discharge all `Z.to_nat` /
  `Z.of_nat` inequalities and the divide-by-positive / product-bound arithmetic.

## Issue 2 — unavailable unqualified Zquot names
- Symptom: `Z_rem_mult` / `Z_quot_exact_full` (unqualified, from `Coq.ZArith.Zquot`)
  are not in scope under the QCP import set.
- Resolution: used the qualified `Z.rem_mul` and `Z.quot_exact` (both available),
  supplying the `b<>0` side condition by `lia`. No extra `Require Import` added.

## Issue 3 — tight bound `i+1 <= 46340` at loop back-edge (entail_wit_2)
- The invariant asserts `i <= 46340`; preserving it after `i++` needs `i <= 46339`.
- Proof: if `i = 46340` then `i*i = 2147395600` and `i*i <= n <= 2147395600` force
  `n = i*i`, so `n % i = 0` (via `Z.rem_mul`), contradicting the "no divisor yet"
  hypothesis `n % i <> 0`. Hence `i < 46340`. Chose the LEFT (natural
  invariant-preservation) disjunct; `entailer!` closed the remaining conjuncts once
  `Hlt` and the extended `forall k` fact were asserted.

## Core math (return_wit_1 / return_wit_2)
- Local `Hdiv : forall d, 2<=d -> (d|n) -> i<=d` (every divisor >= 2 is >= i,
  because no `k in [2,i)` divides n). Proved inline (no helper lemmas, to keep
  proof_manual to witness proofs only).
- return_wit_2 (`ans = n÷i`): for any divisor `j in [2,n)`, the cofactor `c = n/j >= 2`
  satisfies `c >= i` (Hdiv), so `j*i <= j*c = n = i*(n÷i)` gives `j <= n÷i`.
- return_wit_1 (`ans = 1`, n prime here): a divisor `j in [2,n)` would give both
  `j >= i` and cofactor `c >= i`, so `n = j*c >= i*i > n` (loop exited with `i*i>n`),
  contradiction; hence the only divisor `< n` is `1`.

## Result
Full QCP final-check sequence compiles: deps -> goal -> proof_auto -> proof_manual
-> goal_check, all exit 0. All four manual obligations discharged with `Qed`
(no Admitted / admit / extra Axiom in proof_manual.v). No annotation or contract
changes were required.
