# Issues

- Initial annotation-checking round failed because it treated the read-only staged dep spec as an editable predicate-first quality target. Resolution: reran annotation-checking with the runner boundary clarified; deps were treated as external contract input, and only C annotations were changed.
- Symexec initially had no generated target files. Resolution: added C loop invariants and final output assertion, then ran the provided symexec command successfully.
- Manual proof obligations: 12 generated witness lemmas initially contained `Admitted.`. Resolution: vc-checking found all proofable under the current contract; vc-proving produced inline helper-free proofs in scratch, which were integrated into `p107_even_odd_palindrome_proof_manual.v`.
- Cleanup removed active Coq `.tmp` scratch and Coq build artifacts. Two runner/Codex live mountpoints under `logs/.tmp` (`.agents`, `.codex`) reported `Device or resource busy` and could not be deleted from this process.
- No `contract_program_mismatch_blocker` was found.

Final checks passed:

- symexec: success
- coqc deps: success
- coqc goal: success
- coqc proof_auto: success
- coqc proof_manual: success
- coqc goal_check: success
- `Admitted.` / extra `Axiom` scan on manual proof and staged dep: clean
