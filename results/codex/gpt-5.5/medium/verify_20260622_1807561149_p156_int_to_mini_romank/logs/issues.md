# Issues

## Resolved

- Symexec initially failed at the first `append_roman_digit` call because the caller did not expose the exact `roman_thousand_list(original)` prefix shape required by the helper precondition.
  - Fix: added prefix-shape assertions around the helper calls.

- A later symexec run failed because a full assertion dropped live local variables.
  - Fix: carried meaningful local facts for `h`, `t`, and `o` through the assertions.

- VC checking found missing semantic digit identities for prefix accumulation and final return.
  - Fix: preserved `original == number@pre`, digit equalities for `h`, `t`, `o`, and final `roman_output_list(original)` buffer shape.

- `goal_check.v` initially failed because the existing empty manual file prevented symexec from generating the manual skeleton.
  - Fix: backed up the empty manual under the active Coq `.tmp`, regenerated the skeleton, proved all manual witnesses in scratch, and integrated the helper-free manual.

## Final Checks

- Symexec reached the end of `p156_int_to_mini_romank`.
- Dependency-ordered `coqc` passed for `string_bridge.v`, `p156_int_to_mini_romank.v`, generated goal, generated proof_auto, proof_manual, and goal_check.
- `p156_int_to_mini_romank_proof_manual.v` contains no `Admitted.`, `Axiom`, or forbidden top-level helper definitions.

Final Result: Success
