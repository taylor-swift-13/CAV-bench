# Issues Log — p066_digitSum

## Case
- Workspace: `verify_20260720_18522915451_p066_digitSum`
- Target function: `p066_digitSum`
- Proof type: direct proof

## Issue 1: symexec "Lack of assertions in some paths for the loop"
- **Symptom**: First symexec run failed with `fatal error: Error: Lack of assertions in some paths for the loop!` at the `for` loop (line 57).
- **Root cause**: The `for` loop had no `Inv Assert` invariant.
- **Fix**: Added a predicate-first loop invariant capturing:
  - Loop bounds `0 <= i && i <= n` with `n == len && Zlength(l) == len`
  - Core logical property `sum == sum_upper_upto(i, l)` (sum of uppercase ASCII in prefix `l[0..i)`)
  - Supporting facts: non-zero terminator, `ascii_range(l)`, `digit_sum_int_range(l)` (for overflow safety)
  - Memory resource `CharArray::full(s, len + 1, app(l, cons(0, nil)))`
- **Reference examples**: `QCP_demos_LLM/sum.c` (sum-loop invariant pattern), `QCP_demos_LLM/chars.c` (CharArray invariant pattern).

## Issue 2: Stale empty proof_manual.v
- **Symptom**: After first symexec failure, a 0-byte `proof_manual.v` was left behind; the second (successful) symexec run printed "manual proof file not updated. file open failed or file already exists."
- **Fix**: Deleted the stale empty `proof_manual.v` and re-ran symexec, which generated the proper manual obligations.

## Issue 3: Stale .vo conflict from another CAV workspace
- **Symptom**: Compiling deps `p066_digitSum.v` failed with `Required library string_bridge matches several files in path` — another CAV workspace (`verify_20260720_1807251972_p064_vowels_count`) had stale `string_bridge.vo` visible via `-R examples SimpleC.EE`.
- **Fix**: Removed all regenerable build artifacts (`.vo/.glob/.aux/.vok/.vos`) under `SeparationLogic/examples/CAV/`, then recompiled only the current workspace's deps and targets.

## Issue 4: Manual VC proofs — 6 obligations in proof_manual.v
- **Obligations**: `safety_wit_5`, `entail_wit_1`, `entail_wit_2_1`, `entail_wit_2_2`, `entail_wit_2_3`, `return_wit_1`.
- **Key proof techniques**:
  - `app_Znth1` to rewrite `Znth i (l ++ 0::nil) 0` to `Znth i l 0` (valid since `0 <= i < Zlength l`).
  - `digit_sum_int_range` hypothesis provides overflow bounds for `sum_upper_upto i l + Znth i l 0`.
  - Step lemma `sum_upper_upto (i+1) l = sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)` proven inline via `sublist_split` + `sublist_single` + `sum_upper_list` append induction.
  - `is_upper` evaluated via `Z.leb_le` / `Z.leb_gt` for each branch (uppercase 65–90, <65, >90).
  - `return_wit_1` uses `firstn_all2` to show `firstn (Z.to_nat len) l = l` when `Zlength l = len`.
- **Fix iterations**: 
  1. Initial compile: spatial residual after `cancel` in `entail_wit_1` — fixed with `solve [entailer!]`.
  2. `lia` couldn't connect `Znth i (l++0::nil) 0` (hypotheses) with `Znth i l 0` (goal) — fixed by also rewriting `app_Znth1` in hypotheses.
  3. `entail_wit_2_2` goal has no `Znth` term (goal is `sum = sum_upper_upto (i+1) l`), so `rewrite app_Znth1 by lia` on goal failed — removed goal rewrite, kept only hypothesis rewrite.
  4. Hypothesis numbering differs between `entail_wit_2_2` (11 facts, `H6` = sum eq) and `entail_wit_2_1`/`2_3` (12 facts, `H7` = sum eq) — fixed by probing exact context and using correct names.

## Final status
- symexec: success
- deps → goal → proof_auto → proof_manual → goal_check: all compile
- proof_manual.v: no Admitted, no extra Axiom, only witness theorem proofs
