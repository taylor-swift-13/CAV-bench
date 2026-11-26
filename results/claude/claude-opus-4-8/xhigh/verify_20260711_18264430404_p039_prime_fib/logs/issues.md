# issues.md — verify_20260711_18264430404_p039_prime_fib

## Case summary

Target function `prime_fib(int n)` returns the n-th number that is both a Fibonacci
number and prime, for `1 <= n <= 5` (results 2, 3, 5, 13, 89). Contract:

- `Require problem_39_pre_z(n) && 1 <= n && n <= 5 && emp`
- `Ensure prime_fib_spec(n@pre, __return) && emp`

The C file was already fully annotated (function `Require`/`Ensure`, outer-loop `Inv`,
inner primality-test-loop `Inv`). The staged read-only deps `deps/p039_prime_fib.v`
already provides the mathematical spec (`pf_state`, `prime_fib_spec`, `problem_39_pre_z`)
plus the bridging lemmas needed to discharge every VC:
`pf_state_init`, `pf_state_bounds`, `pf_state_sum_bound`, `prime_candidate_mod_nonzero`,
`pf_state_nonprime_step`, `pf_state_prime_step`, `pf_state_prime_return`.

No annotation change was needed; this was symexec + `proof_manual.v` work.

## symexec result

`symexec` succeeded. Manual obligations landed in `p039_prime_fib_proof_manual.v`:
9 witness theorems (`safety_wit_5`, `safety_wit_8`, `entail_wit_1`, `entail_wit_2`,
`entail_wit_3`, `entail_wit_4_1`, `entail_wit_4_2`, `entail_wit_4_3`, `return_wit_1`),
plus 14 `*_split_goal_*` scaffolding lemmas left as `Proof. Abort.` (they are not part
of `Module Type VC_Correct`, so they carry no obligation — kept as generated).
All other safety witnesses are in `proof_auto.v` (QCP-generated, not edited).

## Per-witness proof strategy (all discharged with real proofs)

- `safety_wit_5` (`f1+f2 <= INT_MAX`, back-edge of outer loop): `pre_process`, then
  `pose proof (pf_state_bounds count f2 (f1+f2) PreH4)` to get `f1+f2 <= 144`,
  then `entailer!; lia`.
- `safety_wit_8` (`w*w <= INT_MAX`, inner for-condition): both `\/` disjuncts identical
  and purely arithmetic (`w <= f1_2+1 <= 145`); fully discharged by `pre_process.` alone.
- `entail_wit_1` (initial outer invariant): RIGHT disjunct via `aggressive_pre_process`,
  `entailer!`, then `unfold pf_state; left; repeat split; lia` to prove `pf_state 0 2 (1+2)`.
- `entail_wit_2` (establish inner invariant after swap): RIGHT disjunct via
  `aggressive_pre_process`, `pose proof (pf_state_bounds ...)`, `entailer!`; the four
  reduced conjuncts (`2<=f2`, `f2<=144`, `2<=f2+1`, and the vacuous
  `forall k, 2<=k /\ k<2 -> f2%k<>0`) close with `try lia; intros _ k Hk; lia`.
- `entail_wit_3` (inner for back-edge, `f1%w<>0`): RIGHT disjunct `w+1 <= f1_2+1` follows
  nonlinearly from `w*w <= f1_2 /\ 2<=w`; fully discharged by `aggressive_pre_process.` alone.
- `entail_wit_4_1` (prime found, not last -> next outer iteration): `aggressive_pre_process`,
  `entailer!`, `exact (pf_state_prime_step count f1 f2 n_pre w PreH8 PreH5 PreH2
  (PreH11 PreH19) PreH4 PreH18 PreH1)`.
- `entail_wit_4_2` (isprime=0 composite path): derive the 5 disequalities from
  `PreH10 PreH19` then `exact (pf_state_nonprime_step count f1 f2 PreH8 ...)`.
- `entail_wit_4_3` (divisor-found path, `f1%w=0`): prove `f1 ∉ {2,3,5,13,89}` by
  `prime_candidate_mod_nonzero` (contradicts `f1%w=0`), then `pf_state_nonprime_step`.
- `return_wit_1` (prime found, last -> return f1): `pre_process`, `entailer!`,
  `exact (pf_state_prime_return count_2 f1 f2_2 n_pre w PreH8 PreH5 PreH2
  (PreH11 PreH19) PreH4 PreH18 PreH1)`.

## Issue encountered and resolution

- **`entailer!; nia` / `entailer!.` -> `Error: No such goal`** on `safety_wit_8` and
  `entail_wit_3`. Cause: for the purely-arithmetic disjuncts, `pre_process` /
  `aggressive_pre_process` already run integer automation that closes the goal, so the
  following `entailer!`/`nia` had no goal to act on. Fix: reduce those two proofs to the
  single pre-process tactic. (Witnesses whose conclusion is an opaque `pf_state` /
  `prime_fib_spec` predicate are NOT closed by pre-process and correctly required the
  `entailer!` + explicit lemma `exact`/`apply`.)

## Key facts confirmed

- QCP `%` in goals is `Z.rem` (`Notation "x % y" := (Z.rem x y)` in `SeparationLogic/IntLib.v`),
  matching the deps lemmas stated in `Z.rem`; no mod/rem bridge needed.
- `INT_MAX`/`INT_MIN` are `Notation`s for the literals `2147483647` / `-2147483648`
  (`IntLib.v`), so `lia`/`nia` handle the bound goals directly.
- symexec does not overwrite an existing `proof_manual.v`
  ("manual proof file not updated. file ... already exists"), so the hand-written proof
  survives the runner's re-run.

## Reference material read

- `SeparationLogic/examples/QCP_demos_LLM/eval_proof_manual.v` (`pre_process` + `entailer!` idiom).
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`.
- Prior CAV number-theory memory (`Z.rem` = `%`, back-edge RIGHT disjunct, safety `entailer!` pattern).

## Final check

Full runner sequence re-run from a clean state (symexec preserved manual;
`deps -> goal -> proof_auto -> proof_manual -> goal_check` all `exit=0`).
No `Admitted`, no extra `Axiom`, no forbidden lemma in `proof_manual.v`.
