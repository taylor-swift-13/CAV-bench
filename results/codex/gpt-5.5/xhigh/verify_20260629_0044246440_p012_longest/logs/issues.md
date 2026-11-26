# Issues

- Resolved annotation weakness: loop and row-opening assertions now preserve the array ownership, row well-formedness, bounded size, and longest-prefix invariant needed by symexec.
- Resolved manual VC obligations in `p012_longest_proof_manual.v`: array element opening/merging, string view conversion, prefix preservation for both update branches, and final longest-result spec.
- No contract/program mismatch blocker found.
- Final audit: `p012_longest_proof_manual.v` has no `Admitted`, no `Axiom`, no forbidden lemma names, and only `proof_of_*` witness lemmas.
- Cleanup note: case-local Coq `.tmp` and `.aux` artifacts were removed. `logs/.tmp` contains live runner-managed mounts and was left in place.
