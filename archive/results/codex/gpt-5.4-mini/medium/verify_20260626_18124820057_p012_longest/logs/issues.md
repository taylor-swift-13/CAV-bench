## Issues

1. Missing case-local strategy file for `string.h`.
   - Symptom: `symexec` failed to open `QCP_examples/CAV/verify_20260626_18124820057_p012_longest/string.strategies`.
   - Fix: restored the standard `store_string` rewrite strategy in the active mirror as `QCP_examples/CAV/verify_20260626_18124820057_p012_longest/string.strategies`.

2. Generated C annotation was too weak for `strlen(cur)`.
   - Symptom: `symexec` stopped at `strlen` because the precondition for `store_string(cur, ...)` was not derivable.
   - Fix: ported the working annotation pattern from the earlier solved `p012_longest` source, adding the loop invariant and the `Assert` blocks that bridge `strings[i]`, `row_ptr`, `store_string`, and `row_len_z_12`.

3. Stale logical-path collision during Coq compilation.
   - Symptom: the broad `-R examples SimpleC.EE` mapping caused `p012_longest.vo` from the older workspace to collide with the current case.
   - Fix: compiled with a narrower loadpath that exposes only the libraries needed by this case (`SimpleC.SL`, `SimpleC`, `QCP_demos_LLM`, and the current case directory).

4. Staged dependency proof needed a small proof-order adjustment.
   - Symptom: `SeparationLogic/examples/CAV/verify_20260626_18124820057_p012_longest/deps/p012_longest.v` failed in `longest_prefix_z_12_final_spec` at the `row_string_length_z_12` rewrite.
   - Fix: reordered the rewrite and comparison proof steps so the current staged dependency compiles under the active Coq environment.

5. Current compile/check sequence.
   - `symexec` succeeded for the refreshed C annotation.
   - `coqc` succeeded for `deps/p012_longest.v`, `p012_longest_goal.v`, `p012_longest_proof_auto.v`, `p012_longest_proof_manual.v`, and `p012_longest_goal_check.v` with the narrowed loadpath.
