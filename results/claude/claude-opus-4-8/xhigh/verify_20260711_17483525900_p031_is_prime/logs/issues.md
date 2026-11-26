# issues.md — verify_20260711_17483525900_p031_is_prime

Case: `is_prime(int n)` — trial division primality test.
Spec (deps `p031_is_prime.v`, read-only): `problem_31_spec_z n r := r <> 0 <-> IsPrime (Z.to_nat n)`,
with `IsPrime m := 1 < m /\ forall d:nat, m mod d = 0 -> d = 1 \/ d = m`.

## Status

- symexec: PASS (no annotation change needed; contract + loop `Inv` supplied by runner were sufficient).
- final-check compile sequence (deps -> goal -> proof_auto -> proof_manual -> goal_check): all exit 0.
- proof_manual.v: no `Admitted`, no extra `Axiom` declaration (only the pre-existing `Import ... Axioms` module name in the QCP header), no forbidden lemma. 5 witness `Qed`, 8 `_split_goal_*` `Abort` scaffolds kept verbatim.

## Manual obligations discharged (proof_manual.v)

Five `Admitted` holes replaced with real proofs; the `_split_goal_*` lemmas remain `Abort` (QCP scaffolding, not part of `VC_Correct`).

1. `is_prime_safety_wit_4` — `i*i` no overflow. `left; entailer!; nia` using `2<=i<=46340` (46340^2 = 2147395600 <= INT_MAX).
2. `is_prime_entail_wit_2` — loop back-edge. Proved the RIGHT (strategy-reduced) disjunct matching the three split goals: `n_pre%2<>0`, `n_pre%((i+1)-1)<>0`, `(i+1-1)^2<=n_pre`, `i+1<=46340`.
   - `n_pre%2<>0`: k=2 instance — `PreH1` when `i=2`, else `PreH6` with `k=2`.
   - `i+1<=46340` (i.e. `i<=46339`): boundary argument. If `i=46340`, `PreH2` + `PreH9` force `n_pre = 46340*46340`, then `Z.rem_mul` gives `n_pre % 46340 = 0`, contradicting `PreH1`.
3. `is_prime_return_wit_1` — return 1 ⟹ `IsPrime (Z.to_nat n_pre)` (main burden).
   - `1<m` from `n_pre>=2` via `Z2Nat.inj_le`.
   - For a divisor `d` of `m` (from `Nat.Lcm0.mod_divide`), rule out `d∈{0,1,m}`; otherwise take complement `e` with `m=e*d`, both `>=2`. Since `I*I>m` (`I=Z.to_nat i`, from loop-exit `i*i>n_pre` via `Z2Nat.inj_mul`/`Z2Nat.inj_lt`), `min(d,e)<I`. That factor `s∈[2,I)` maps to `k=Z.of_nat s∈[2,i)` and divides `n_pre`, so `Z.rem n_pre k = 0` (`Z.rem_divide`), contradicting invariant `PreH5`.
4. `is_prime_return_wit_2` — found divisor `i` ⟹ `~IsPrime`. `Z.rem n_pre i = 0` ⟹ `(i|n_pre)` ⟹ `Nat.divide (Z.to_nat i) m`; feed to `IsPrime`'s `forall d`, but `2<=Z.to_nat i<Z.to_nat n_pre` (since `i*i<=n_pre`, `i>=2`), contradiction.
5. `is_prime_return_wit_3` — `n<2` ⟹ `~IsPrime` (`Z.to_nat n_pre <= 1` contradicts `1<m`).

## Key facts learned / bridges used

- QCP `%` in goals is `Z.rem` (confirmed by `exact` against `Z.rem n_pre i = 0`).
- `IsPrime` is nat-based; program reasons in Z. Bridges: `Z.rem_divide`, `Nat.Lcm0.mod_divide`,
  `Z2Nat.inj_le/inj_lt/inj_mul`, `Nat2Z.inj_le/inj_lt/inj_mul`, `Z2Nat.id`, `Z.rem_mul`, `Nat.mod_0_r`, `Nat.mul_le_mono`.
- `apply Z2Nat.inj_le; lia` and `apply Nat2Z.inj_le; lia` work directly (Coq `apply` sees through the `<->`).
- entail_wit back-edge: proving the RIGHT `\/` disjunct (post-strategy) is the intended path; `entailer!` auto-closes once the reduced pure facts are `assert`ed into context.
- No `annotation-bug`, no `contract_program_mismatch_blocker`: the runner-supplied `Inv` (incl. `(i-1)^2<=n@pre` and the exclusion invariant) is exactly what the proofs need.

## Examples / docs consulted

- Repo skill `../skills/verify/SKILL.md`; QCP skills verification-orchestrator, annotation-filling/checking, vc-checking, vc-proving, final-check + docs (predicate-first, common-annotation-errors, forbidden_lemma).
- Prior CAV idioms (memory `qcp-cav-annotation-patterns.md`): `%`=`Z.rem`, back-edge RIGHT-disjunct proof pattern, split_goal `Abort` scaffolding, symexec not overwriting proof_manual.
