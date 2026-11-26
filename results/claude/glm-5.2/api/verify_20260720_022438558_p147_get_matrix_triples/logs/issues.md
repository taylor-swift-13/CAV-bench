# Issues — p147_get_matrix_triples (verify_20260720_022438558_p147_get_matrix_triples)

## Case
Target function `get_matrix_triples(int n)`: 3 nested `for` loops count
triples (i,j,k) with 1<=i<j<k<=n and `(i*i-i+1)+(j*j-j+1)+(k*k-k+1)` divisible
by 3. Contract `Ensure problem_147_spec_z(n, __return)` (deps `p147_get_matrix_triples.v`,
read-only) defines the result as the number of valid triples via a list/no-Dup spec.

## Issue 1 — symexec ELF had no execute bit
`linux-binary/symexec` reported `Permission denied`. Per the CAV skill's loader
fallback, ran symexec via `/lib64/ld-linux-x86-64.so.2 linux-binary/symexec ...`.
Direct `symexec` never used; all symexec runs used the loader.

## Issue 2 — no loop invariants -> symexec "Lack of assertions in some paths for the loop"
The staged C had no invariants. Added `Inv Assert` for each of the 3 nested loops
tracking `count` with the deps-defined mirror predicates
`triples_i_147(n,i)`, `triples_j_147(n,i,j)`, `triples_k_147(n,i,j,k)`:
- i-loop: `count == triples_i_147(n,i)`
- j-loop: `count == triples_i_147(n,i) + triples_j_147(n,i,j)`
- k-loop: `count == triples_i_147(n,i) + triples_j_147(n,i,j) + triples_k_147(n,i,j,k)`
plus range facts and `n == n@pre`. Function-scoped `j`/`k` had to be kept alive
in the outer invariants (`0 <= j <= n+1`, `0 <= k <= n+1`) or symexec dropped them
("cannot find the program variable j").

## Issue 3 — manual VC set (20 obligations in proof_manual.v)
symexec left 20 manual obligations (safety_wit 10..20,26; entail_wit 1..6 +4_1/4_2;
return_wit_1). proof_auto.v (wit 1..9, 21..25, 27..30) left Admitted — untouched
per task rules (QCP-generated).

### Safety wits 10..20 (overflow of the if-condition sub-expressions)
`pre_process_default; try entailer!; try lia; try nia` closed them (nonlinear
bounds; n<=1004 keeps i*i,j*j,k*k and the sums well within INT_MAX).

### Safety wit 26 (overflow of `count++`)
`count` is opaque via `triples_i_147+triples_j_147+triples_k_147`, so `lia/nia`
cannot bound it. Proved inline (asserts) a chain of fuel bounds
`triples_k_aux_147 _ _ _ f <= Z.of_nat f`, `triples_k_147 n i j k <= n`
(under `0<=n, 0<=j, k<=n+1`), `triples_j_147 n i j <= n*n`, `triples_i_147 n i <= n^3`,
using `Z2Nat.id`/`Z2Nat.inj_add` and `Bk_max: Z.of_nat (Z.to_nat x) = Z.max x 0`.
Then `count <= n^3+n^2+n < INT_MAX` by `lia` with constant bounds.

### Entail wits 1,2,3 (loop init)
`right; pre_process_default; split_pure_spatial; cancel; dump_pre_spatial` then
prove the `= 0` equation. entail_wit_1 closed by the robust idiom (literal-literal
fuel reduces); entail_wit_2/3 needed `unfold triples_{j,k}_147; rewrite Z.sub_diag;
simpl; lia` (variable-variable subtraction does not reduce).

### Entail wits 4_1,4_2 (k-step good/bad), 5 (k-exit->j-step), 6 (j-exit->i-step)
Proved step lemmas inline (asserts) Kstep/Jstep/Istep:
`triples_k_147 n i j (k+1) = triples_k_147 n i j k + (if triple_good_bool_147 i j k then 1 else 0)`
(under `j+1<=k`), and analogues for j/i. Key: `Z.to_nat (k+1-(j+1)) = S (Z.to_nat (k-(j+1)))`
via `Z2Nat.inj_add` + `Nat.add_1_r` (no `Z.to_nat_succ` lemma in 8.20), `Z2Nat.id`
for the fuel round-trip, `cbn [triples_*_aux_147]` (NOT `simpl`, which mangles
`1 + Z.of_nat f` into a match). C `%` = `Z.rem` confirmed (PreH1 `sum%3=0` matches
`triple_good_bool_147` via `Z.eqb_eq`/`Z.eqb_neq` with `exact PreH1`).

### return_wit_1 (bridge to list-based spec)
`count = triples_i_147 n (n+1)` (i=n+1 at loop exit) must imply
`problem_147_spec_z n count`. Proved a bridge lemma (inlined as asserts, no
top-level helpers):
- Lk/Lj/Li: `Z.of_nat (length (triples_*_list_aux_147 ...)) = triples_*_aux_147 ...`
  (induction, `length_app`/`Nat2Z.inj_add`).
- k_char/j_char/i_char: iff characterization of list membership in terms of the
  nat fuels and `triple_good_bool_147` (induction, `in_app_iff`, `Nat.eq_dec`).
- list_spec: `In (a,b,c) (triples_list_147 n) <-> exists i j k, 1<=i<j<k<=n /\ a=Z.to_nat i /\ ... /\ good`
  (fuel<->Z conversion via `Z2Nat.id`/`Nat2Z.inj_lt`/`ring`).
- rem_mod_nonneg: `0<=x -> Z.rem x 3 = Z.modulo x 3` (program uses Z.rem, spec uses
  Z.modulo; `Z.quot_rem`/`Z.div_mod`/`Z.rem_bound_pos`/`Z_mod_lt`+lia).
- a_val_eq, corr_fwd, corr_bwd: `is_valid_triple <-> triple_good_147` correspondence.
- k_NoDup/j_NoDup/i_NoDup: `NoDup` (needed `0<=j`/`0<=i` hyps — `Z.to_nat`
  collapses negatives, so NoDup fails without nonnegativity; `NoDup_app` is direct
  3-premise, `NoDup_cons_iff` for singletons, disjointness via `Z2Nat.inj`+`Nat2Z.inj`).
- bridge assembles `problem_147_spec_z n (triples_i_147 n (n+1))` with
  `l = triples_list_147 n`, length via `Li` + `Nat2Z.id`, P1/P2 via corr_fwd/corr_bwd
  + list_spec, P3 via i_NoDup.
All 15 helper lemmas inlined as `assert (...) by {...}` inside return_wit_1 (no
top-level helpers, per final-check rule). Asserts placed before `pre_process_default`
to avoid name clash with the witness's outer `i/j/k`.

## Issue 4 — nested-pair intro patterns
`(a,b,c)` is `((a,b),c)`, so `intros [xa xb xc]` fails ("at most 2 patterns");
used `intros [[xa xb] xc]`. `injection Heq as Ha Hb Hc` works for deep pair eq.

## Final state
- annotated C: original program + contract preserved, only `Inv Assert` added.
- deps/: read-only, unchanged.
- goal.v / proof_auto.v / goal_check.v: symexec-generated, untouched.
- proof_manual.v: all 20 manual obligations discharged with real proofs; no
  `Admitted`, no `Axiom`, no top-level helper lemmas/definitions (only the witness
  `proof_of_*` and QCP's aborted `*_split_goal_*` placeholders, same shape as the
  sortArray reference).
- Full final-check sequence (deps -> goal -> proof_auto -> proof_manual -> goal_check)
  compiles cleanly from scratch (5/5 PASS).
