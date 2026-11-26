# Issues Log: p040_triples_sum_to_zero

## Case
- **Input C**: `QCP_examples/CAV/verify_20260721_21001029473_p040_triples_sum_to_zero/verify_20260721_21001029473_p040_triples_sum_to_zero.c`
- **Coq dir**: `SeparationLogic/examples/CAV/verify_20260721_21001029473_p040_triples_sum_to_zero/`
- **Target function**: `p040_triples_sum_to_zero` (triple nested loop, checks if any 3 distinct array elements sum to zero)

## Starting State (from prior agent handoff)
- C file annotated with `Inv Assert` for all 3 loops using `scanned_i`/`scanned_j`/`scanned_k` predicates.
- Symexec succeeded; deps, goal, proof_auto compiled.
- proof_manual.v had compile error at line 79 (`symmetry` applied to wrong goal).

## Issues Found and Fixed

### 1. entail_wit_1: spurious `symmetry. exact Hlen.`
- **Symptom**: `Error: The relation (scanned_i input_l) is not a declared symmetric relation.`
- **Root cause**: After `split_pures; dump_pre_spatial; try solve_pure`, the equality goal `l_size_pre = Zlength(input_l)` was already solved by `lia` in `solve_pure` (using `Hlen : Zlength input_l = l_size_pre`). Only `scanned_i input_l l_size_pre 0` remained. The `symmetry` tactic was then applied to this `scanned_i` goal, treating `scanned_i input_l` as a binary relation.
- **Fix**: Removed the spurious `symmetry. exact Hlen.` line. The remaining `scanned_i ... 0` goal is vacuously true (p < 0 contradicts 0 <= p).

### 2. entail_wit_5: `exact H` type mismatch for `scanned_j` subgoal
- **Symptom**: `Error: No matching clauses for match.`
- **Root cause**: After `unfold scanned_k; split`, the first subgoal is `scanned_j input_l l_size_pre i j`. The proof tried `match goal with H: scanned_k ... => exact H end`, but `exact H` fails because `scanned_k ...` (a conjunction) is not definitionally equal to `scanned_j ...` (its first component).
- **Fix**: Changed to `unfold scanned_k in H; destruct H as [Hsj _]; exact Hsj` to extract the `scanned_j` component from the `scanned_k` hypothesis.

### 3. entail_wit_6: searching for non-existent `scanned_i` hypothesis
- **Symptom**: `Error: No matching clauses for match.`
- **Root cause**: In the `p ≠ i` case, the proof searched for `scanned_i` in context, but the precondition only has `scanned_j input_l l_size_pre i j` (which contains `scanned_i` as its first component).
- **Fix**: Changed to `match goal with H: scanned_j ... => unfold scanned_j in H; destruct H as [Hsi _]; unfold scanned_i in Hsi; apply Hsi; ...`.

### 4. return_wit_1: bracket mismatch + fragile 6-case proof
- **Symptom**: `Error: Syntax error: '|' or ']' expected (in [or_and_intropattern]).`
- **Root cause 1**: The inline `intros [i' [j' [k' [Hne1 [Hne2 [Hne3 [[Hi'0 Hi'n] [[Hj'0 Hj'n] [[Hk'0 Hk'n] Hsum]]]]]]]]` pattern had 12 opening `[` but only 11 closing `]`.
- **Root cause 2**: Even if parsed, `apply (H i' j' k')` with `try` tactics only works for the `i' < j' < k'` ordering, not all 6 permutations.
- **Fix**: Replaced with `destruct Hexist as [...]` (separate from `intros`) and a `first [...]` block trying all 6 permutations of `(i', j', k')`, each with `[split; lia | lia | lia | lia | unfold triple_sum_zero; lia]`. Exactly one permutation matches the actual ordering; `lia` handles all subgoals using bounds from context.

### 5. return_wit_2: `exact I` for `true = true` and `exists i j k` syntax
- **Symptom 1**: `exact I` proves `True`, not `true = true` (eq_refl).
- **Fix 1**: Changed to `reflexivity`.
- **Symptom 2**: `exists i j k` is parsed as `exists (i j k)` (single witness), causing `Error: Not the right number of missing arguments`.
- **Fix 2**: Changed to `exists i. exists j. exists k.`
- **Symptom 3**: `repeat split` generates 10 subgoals (since `0 <= i < Zlength` splits into two atoms), but the proof only had 7 bullets.
- **Fix 3**: Changed to `repeat split; try lia; try assumption` to handle all 10 subgoals uniformly.

## Verification
- All 10 manual VCs (safety_wit_6, safety_wit_7, entail_wit_1–6, return_wit_1–2) proven with genuine proof work.
- Full compilation chain passes: deps → goal → proof_auto → proof_manual → goal_check.
- No `Admitted` or extra `Axiom` in proof_manual.v or deps.
- QCP-generated `Axiom` declarations in goal.v are overridden by `Lemma` proofs in proof_manual.v.
- Temporary files (.tmp/, .aux) cleaned up.
