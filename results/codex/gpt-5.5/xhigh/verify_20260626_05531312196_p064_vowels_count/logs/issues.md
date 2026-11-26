# Issues

- Symexec initially failed at the main `for` loop with `Lack of assertions in some paths for the loop`.
  - Resolution: added a complete `Inv Assert` before the loop, preserving the executable C and function contracts. The invariant records bounds, string ownership, non-null characters, and `count == count_regular_vowels_upto(i, l)`.

- The first successful symexec preserved an empty existing `p064_vowels_count_proof_manual.v`, which made `goal_check.v` fail because manual witness lemmas were missing.
  - Resolution: moved the empty manual aside under active-case scratch, reran symexec, and generated the current manual witness skeleton.

- Manual proof initially depended on a scratch helper lib, but the fixed runner compile sequence does not compile a separate case helper file.
  - Resolution: integrated a standalone `p064_vowels_count_proof_manual.v` with only the 16 generated witness lemmas and proof-local helper assertions. No helper lib, `Admitted`, `Axiom`, or forbidden top-level definition remains.

- Local final-check encountered stale bare `string_bridge.vo` files from unrelated CAV workspaces under the broad `-R examples SimpleC.EE` load path.
  - Resolution: removed only the stale compiled Coq byproducts, not source files, so the exact active-case commands resolve the staged `deps/string_bridge.v`.

- `logs/.tmp` could not be removed because it is mounted/busy in this execution environment.
  - Impact: no runner log files were written there; the only active log files are `issues.md` and `metrics.md`.

No contract/program mismatch was found.
