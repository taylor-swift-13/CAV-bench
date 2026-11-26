# Issues Log: p100_make_a_pile

## Case
- Input C: `p100_make_a_pile.c` (target function: `p100_make_a_pile`)
- Verification mode: direct proof
- Contract: given positive integer n, make a pile of n levels; level i has n+2*i stones

## Annotation
- Loop `Inv Assert` added tracking `exists l` with `IntArray::seg(data, 0, i, l) * IntArray::undef_seg(data, i, n)` plus `n == n@pre` bridge and `forall k, 0<=k<i -> l[k] == n + 2*k`
- Symexec passes, generates goal/proof_auto/proof_manual/goal_check .v files
- Annotation was completed by prior agent; no annotation changes needed in this session

## Manual VCs (5 total)
1. `safety_wit_3` — pile_int_range bounds check. Proven by prior agent.
2. `safety_wit_4` — same pattern. Proven by prior agent.
3. `entail_wit_1` — loop init: undef_full -> undef_seg, seg_empty, pure goals. Proven by prior agent.
4. `entail_wit_2` — loop step: Exists (l_2 ++ (n0+2*i)::nil), cancel, app_Znth1/2. Proven by prior agent.
5. `return_wit_1` — return witness: **FAILED on handoff, fixed in this session.**

## return_wit_1 Fix Details

### Root causes (5 bugs in prior agent's proof)
1. **Length equality proof (Nat2Z.inj + Nat2Z.id)**: `apply Nat2Z.inj` on goal `length l = Z.to_nat n0` (a nat=nat goal) doesn't apply since `Nat2Z.inj` requires `Z.of_nat _ = Z.of_nat _`. Then `rewrite Nat2Z.id` failed because no `Z.to_nat (Z.of_nat _)` subterm existed.
   - Fix: Assert `HZ : Z.of_nat (length l) = n0`, then `rewrite <- HZ; rewrite Nat2Z.id; reflexivity`.

2. **HLHS proof (unfold Znth on wrong goal)**: Prior code did `unfold Znth; rewrite Nat2Z.id` on goal `nth m l 0 = ...`, but `Znth` wasn't in the goal.
   - Fix: Assert `Heq : Znth (Z.of_nat m) l 0 = nth m l 0` (proven by `unfold Znth; rewrite Nat2Z.id; reflexivity`), then `rewrite <- Heq` to convert `nth m l 0` to `Znth (Z.of_nat m) l 0`, then apply the forall hypothesis.

3. **nth_indep implicit args**: `nth_indep` has `A` and `n` implicit. Passing `_` as first explicit arg consumed `l` position, causing type mismatch ("m has type nat while expected list Z").
   - Fix: Use `@nth_indep Z (map ...) m 0%Z (f 0%Z)` with all args explicit.

4. **map_nth beta-reduction**: After `nth_indep` changed default to `(fun j => n0+2*j) 0%Z`, Coq beta-reduced it, so `map_nth`'s pattern `nth n (map f l) (f d)` couldn't match (no function application as default).
   - Fix: Use `set (f := fun j : Z => n0 + 2 * j)` to create a local constant, preventing beta-reduction. After `nth_indep` sets default to `f 0%Z`, `map_nth` matches with `?f = f`, `?d = 0%Z`.

5. **nth_map wrong name**: Prior code used `nth_map` which doesn't exist in Coq 8.20 stdlib.
   - Fix: Use `map_nth` (correct name).

6. **problem_100_spec split**: `problem_100_spec` unfolds to `n>0 /\ Zlength out = n /\ forall ...` (right-associative `/\`). One `split` produces 2 goals, not 3. Second `lia` tried to prove `Zlength l = n0 /\ forall ...` (a conjunction), which `lia` can't handle.
   - Fix: Use `split; [ lia | split; [ lia | intros k Hk; ... ] ]` to split both `/\` levels.

### Final proof structure for return_wit_1
- `Exists l n0 data_2` — witnesses
- `assert (Hi : i = n0) by lia; rewrite Hi` — from i>=n0 and i<=n0
- `rewrite IntArray.undef_seg_empty; sep_apply (IntArray.seg_to_full ...)` — spatial
- `split_pure_spatial` — separate spatial (cancel) from pure
- Pure goals: `out<>0`, `data_2<>0`, `n0=n0`, `n0=Zlength l` — all by `lia`
- `l = make_pile n0` — by `list_eq_nth` with length proof via `Nat2Z.id` and nth equality via `Znth` conversion + `Zseq_nth` + `map_nth`
- `problem_100_spec n0 l` — by `split; [lia | split; [lia | apply H; split; lia]]`

## Final Status
- All 5 manual VCs proven and compiling
- No `Admitted` or `Axiom` in proof_manual.v or deps
- Full dependency-ordered compilation (deps -> goal -> proof_auto -> proof_manual -> goal_check) passes
- Temp files (.aux, .tmp backups) cleaned up

Final Result: Success
