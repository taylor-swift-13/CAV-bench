# Issues

## Parser-facing C surface issues

- Initial symexec failed on angle-bracket system includes. Resolved by using the QCP mirror's bare verification headers only.
- Symexec then failed on `(size_t)` because the mirror had no `size_t` declaration. Added a local `size_t` typedef and a QCP-side `malloc` declaration/spec.
- `NULL` was replaced with `(void *)0`, matching QCP example style.

## Struct-return cleanup

- Returning the local struct `out` left QCP unable to read/reclaim the local struct value.
- A direct compound literal return was rejected by the QCP parser.
- Resolved by using scalar locals `out_size` and `out_data`, then returning through a small `make_FloatArray` constructor helper. This preserves the executable behavior of the verified path and avoids QCP's local-struct cleanup gap.

## Import/load-path issue

- Adding `int_array_def.h` unnecessarily caused generated imports of shared array strategy modules that were not part of this case's final compile closure.
- Removed the unused include and regenerated the artifacts.

## Final status

- Symexec completed to file end.
- `p062_derivative_proof_manual.v` has no manual obligations and contains no `Admitted.`, `Abort.`, extra `Axiom`, helper lemma, or forbidden lemma usage.
- Ordered Coq check passed for deps, goal, proof_auto, proof_manual, and goal_check.

Final Result: Success
