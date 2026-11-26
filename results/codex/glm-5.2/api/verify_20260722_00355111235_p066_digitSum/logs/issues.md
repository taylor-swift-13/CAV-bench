# Issues Log — p066_digitSum

## Case
- Input C: `QCP_examples/CAV/verify_20260722_00355111235_p066_digitSum/verify_20260722_00355111235_p066_digitSum.c`
- Target function: `p066_digitSum`
- Proof type: direct proof

## Issue 1: Missing loop invariant — symexec failure
- **Symptom**: `symexec` failed with `fatal error: Error: Lack of assertions in some paths for the loop!` at line 57.
- **Root cause**: The `for` loop in `p066_digitSum` had no `Inv Assert`.
- **Fix**: Added loop invariant capturing the key mathematical property `sum == sum_upper_upto(i, l)` plus range/memory/preserved facts. Pattern modeled after `QCP_demos_LLM/sum.c` and `chars.c`.
- **Resolution**: symexec succeeded after adding the invariant.

## Issue 2: proof_manual.v not generated (0-byte file)
- **Symptom**: symexec warned `manual proof file not updated. file open failed or file already exists.` and proof_manual.v was 0 bytes.
- **Root cause**: A 0-byte proof_manual.v was pre-staged by the runner, preventing symexec from writing the manual obligations.
- **Fix**: Moved the stale 0-byte file to `.tmp/`, re-ran symexec, which correctly generated 6 manual proof obligations.

## Issue 3: string_bridge.vo conflict during deps compilation
- **Symptom**: `coqc deps/p066_digitSum.v` failed: `Required library string_bridge matches several files in path` — found in both p064 and p066 case deps directories.
- **Root cause**: Both cases share `string_bridge.v`; compiling it in both creates duplicate root-level `.vo` modules visible via `-R examples SimpleC.EE`.
- **Fix**: Moved the current case's `string_bridge.vo`/`.glob` to `.tmp/`; relied on the p064 case's identical `string_bridge.vo` for `Require Import string_bridge`.

## Issue 4: Hypothesis name mismatch across witnesses
- **Symptom**: `entail_wit_2_2` compilation failed with type mismatch — `H4` was `0 <= len` instead of expected `Zlength l = len`.
- **Root cause**: `entail_wit_2_2` has only one `Znth` condition (`< 65`), while `entail_wit_2_1` and `entail_wit_2_3` have two (`>= 65` and `<= 90` / `> 90`), shifting all hypothesis names by 1.
- **Fix**: Checked exact proof states via `Show` for each witness and adjusted hypothesis references accordingly.

## Issue 5: Step lemma `;`-chain goal count
- **Symptom**: `induction n; ...; destruct l' as [|x xs]; [inversion Hlen | ]` failed with `Incorrect number of goals (expected 4 tactics)`.
- **Root cause**: `;`-chaining `induction` with `destruct` creates 4 goals, but `[...|...]` only provides 2 branches.
- **Fix**: Restructured to `induction n; intros l' Hlen.` then `- destruct ...` / `- destruct ...` within each induction branch.

## Issue 6: `Z2Nat.id` rewrite direction in return_wit_1
- **Symptom**: `rewrite Z2Nat.id by lia` failed: `Found no subterm matching "Z.of_nat (Z.to_nat ?M)"`.
- **Root cause**: `Z2Nat.id` rewrites `Z.of_nat (Z.to_nat n)` (Z→nat→Z round-trip), not `Z.to_nat (Z.of_nat n)` (nat→Z→nat round-trip) needed here.
- **Fix**: Used `rewrite firstn_all2 by (rewrite Zlength_correct; lia)` instead, which directly handles the `firstn (Z.to_nat (Zlength l)) l = l` reduction.

## Final state
- All 6 manual proof obligations discharged with real proof work.
- Full final-check sequence passes: symexec → deps → goal → proof_auto → proof_manual → goal_check.
- No `Admitted` or extra `Axiom` in `proof_manual.v`; only witness theorem proofs.
- Temporary files (`.tmp/`, `.aux`, `.vo`, `.glob`) cleaned up.

Final Result: Success
