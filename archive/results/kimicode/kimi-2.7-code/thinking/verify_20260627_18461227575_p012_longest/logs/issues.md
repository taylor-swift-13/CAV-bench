# Issues Log: p012_longest

## Issue 1: Missing loop invariant caused strlen precondition failure
- **Location**: `QCP_examples/CAV/verify_20260627_18461227575_p012_longest/verify_20260627_18461227575_p012_longest.c:61`
- **Symptom**: `fatal error: Cannot derive the precondition of function strlen for spec (null)`
- **Root cause**: The staged C file had no `Inv Assert` for the `for` loop, so QCP did not know that `strings[i]` pointed to a valid C string when calling `strlen`.
- **Fix**: Added a predicate-first loop invariant around the mathematical prefix predicate `longest_prefix_z_12(rows, i, best_idx, best)`, together with `@pre` bridges for `strings`/`strings_size`, the `CharPtrArray2::full` resource, and the necessary intermediate `Assert`s to split/merge the pointer array around `strings[i]`.

## Issue 2: Empty `p012_longest_proof_manual.v` after first successful symexec
- **Location**: `SeparationLogic/examples/CAV/verify_20260627_18461227575_p012_longest/p012_longest_proof_manual.v`
- **Symptom**: After the first symexec success, `proof_manual.v` remained 0 bytes with warning `manual proof file not updated. file open failed or file already exists.`
- **Root cause**: The failed symexec runs had already created an empty `proof_manual.v`; the later successful run refused to overwrite the existing file.
- **Fix**: Removed the empty `proof_manual.v` and reran symexec, which then produced the correct manual-proof skeleton.

## Issue 3: `proof_of_longest_return_wit_2` initially relied on a forbidden lemma
- **Location**: `SeparationLogic/examples/CAV/verify_20260627_18461227575_p012_longest/p012_longest_proof_manual.v`
- **Symptom**: Reference proof used `derivable1_trans`, which is listed in `.agents/skills/verification-orchestrator/docs/forbidden_lemma.md` (#19).
- **Fix**: Replaced the transitivity step with the `Left` tactic (which rewrites with `derivable1_orp_intros1`) followed by `entailer!` and `problem_12_spec_none_z_intro`.

## Final state
- Symbolic execution reaches end-of-function.
- All manual VC lemmas in `p012_longest_proof_manual.v` are proved with real proof scripts.
- Dependency-ordered final-check sequence (`deps -> goal -> proof_auto -> proof_manual -> goal_check`) succeeds.
- No `Admitted` or forbidden lemmas remain in `p012_longest_proof_manual.v`.
