# Issues Log: p131_digits verification

## Case
- C file: `QCP_examples/CAV/verify_20260722_0453254289_p131_digits/verify_20260722_0453254289_p131_digits.c`
- Target function: `p131_digits` (product of odd digits of n; 0 if none)
- Coq dir: `SeparationLogic/examples/CAV/verify_20260722_0453254289_p131_digits/`

## Prior Work (from handoff)
A previous LLM had completed:
1. Annotation (loop invariant with `digits_state` predicate)
2. Symexec generation of goal/proof_auto/proof_manual/goal_check
3. Helper lib `p131_digits_lib.v` with 7 lemmas (all proven, compiles clean)
4. deps, lib, goal, proof_auto all compile

The prior LLM was blocked on writing proofs for 5 manual VCs due to uncertainty
about the separation-logic tactic framework (specifically `split_pure_spatial` +
`dump_pre_spatial` interaction).

## Resolution

### Tactic pattern discovery
Tested the proof state interactively using `.tmp/test_state.v`:
- After `pre_process`, pure facts H–H9 are extracted as hypotheses.
- For **safety VCs** (post-condition is pure, pre has heap cells): use
  `pre_process. split_pures.` then `dump_pre_spatial` on each subgoal.
  The heap cells are automatically framed out.
- For **entail/return VCs** (both sides have `emp` spatial): use
  `pre_process. split_pure_spatial.` then `cancel emp` for the spatial
  subgoal, then `split_pures` + `dump_pre_spatial` for each pure subgoal.
- For single-proposition post (return VCs): `split_pure_spatial` then
  `cancel emp` then `unfold problem_131_spec. dump_pre_spatial. split.`

### sac scope notation
Verified that in `sac` scope: `n % 10 = Z.rem n 10` and `n ÷ 10 = Z.quot n 10`
(by `reflexivity` test). This allows using lib lemmas that reference `Z.rem`/`Z.quot`
directly in proofs that operate in `sac` scope.

### 5 Manual VCs proven
1. **safety_wit_12**: Prove `prod * (n%10) <= INT_MAX` and `INT_MIN <= prod*(n%10)`.
   - Upper bound: `digits_state n_pre 1 0 = tail_odd_prod n_pre` (by definition),
     step lemma unfolds invariant to `digits_state (n÷10) (prod*(n%10)) 1`,
     `digits_state_lower` gives `prod*(n%10) <= digits_state (n÷10) ...`,
     transitivity with `tail_odd_prod n_pre <= INT_MAX`.
   - Lower bound: `0 <= prod`, `0 <= n%10` → `0 <= prod*(n%10)`, `lia`.

2. **entail_wit_2_1** (odd digit): 9 pure subgoals. Key subgoal:
   `digits_state n_pre 1 0 = digits_state (n÷10) (prod*(n%10)) 1` via step lemma
   + `rem_odd_iff` + invariant rewrite. Overflow bound same as safety_wit_12.

3. **entail_wit_2_2** (even digit): 9 pure subgoals. Key subgoal:
   `digits_state n_pre 1 0 = digits_state (n÷10) prod has` via step lemma (even branch,
   `Z.odd (Z.rem n 10) = false` derived by case analysis) + invariant rewrite.

4. **return_wit_1** (has≠0, n≤0): `has=1`, `n=0` from hypotheses.
   `digits_state 0 prod 1 = prod` by `cbn` computation. Invariant gives
   `prod = digits_state n_pre 1 0`. `n_pre > 0` from `1 <= n_pre`.

5. **return_wit_2** (has=0, n≤0): `n=0`, `has=0`.
   `digits_state 0 prod 0 = 0` by `cbn` computation. Invariant gives
   `0 = digits_state n_pre 1 0`.

### Compilation
Full dependency-ordered sequence compiles clean (exit 0 for all):
deps/p131_digits.v → p131_digits_lib.v → p131_digits_goal.v →
p131_digits_proof_auto.v → p131_digits_proof_manual.v → p131_digits_goal_check.v

No `Admitted` or extra `Axiom` in proof_manual.v or lib.

## Reference examples consulted
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — tactic patterns
  (`pre_process`, `split_pure_spatial`, `cancel`, `split_pures`, `dump_pre_spatial`, `lia`)
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md` — tactic reference
