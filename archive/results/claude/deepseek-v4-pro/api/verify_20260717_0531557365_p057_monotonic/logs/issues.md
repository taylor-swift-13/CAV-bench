# Issues for p057_monotonic

## Issue 1: Missing loop invariant annotation
- **Phenomenon**: The original C file had no loop invariant, causing symexec to fail to generate verification conditions.
- **Location**: `verify_20260717_0531557365_p057_monotonic.c` line 22 (before the for loop)
- **Fix**: Added `Inv Assert` with the loop invariant using `problem_57_prefix_z(input, i, incr, decr)` along with resource and bounds facts.
- **Resolution**: Annotation added and symexec succeeded.

## Issue 2: Parse error with `<>` syntax
- **Phenomenon**: `input <> []` caused a parse error in QCP's annotation parser.
- **Fix**: Replaced `input <> []` with `problem_57_pre_z(input)` which is the predicate defined in the deps file.
- **Resolution**: Parse error resolved.

## Issue 3: Separation logic entailment vs pure proposition
- **Phenomenon**: The `proof_manual.v` witnesses are separation logic entailments (`TT && emp |-- "P" && emp`), not pure propositions. Initial attempts used `split` on the wrong goal type.
- **Fix**: Used `solve_pure_entailment` Ltac that intros the model, destructs the hypothesis, unfolds `andp` and `coq_prop`, then proves the pure proposition.
- **Resolution**: All 7 manual witnesses proved.

## Issue 4: Destruct patterns for problem_57_prefix_z
- **Phenomenon**: `problem_57_prefix_z` is a conjunction of two disjunctions, requiring nested destruct patterns.
- **Fix**: Used `destruct ... as [[[Hincr_eq Hnd] | [Hincr_eq Hnot_nd]] Hdecr_case]` pattern.
- **Resolution**: Correct pattern applied.

## Issue 5: `Zlength input` vs `l_size_pre` mismatch in return witnesses
- **Phenomenon**: `problem_57_spec_z` uses `Zlength input` but the proof had `l_size_pre` after substitution.
- **Fix**: Used `rewrite PreH5` (or `rewrite PreH4`) to rewrite `Zlength input` to `l_size_pre`.
- **Resolution**: Rewrite applied correctly.

## Issue 6: Contradiction from `incr = 0` and `incr = 1`
- **Phenomenon**: `apply PreH1` where PreH1 is an equality (`incr = 1`) failed to produce `False`.
- **Fix**: Used `rewrite Hincr_eq in PreH1; discriminate PreH1` for equality contradictions.
- **Resolution**: All contradictions resolved.