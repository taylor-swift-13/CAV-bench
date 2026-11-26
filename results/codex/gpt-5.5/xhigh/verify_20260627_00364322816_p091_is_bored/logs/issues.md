# Issues

Case: `p091_is_bored`

## Resolved

- Missing loop annotation in the staged C prevented generation of meaningful proof obligations.
  - Resolution: added internal loop invariants and assertions tracking `bored_sum_prefix`, `bored_isstart_prefix`, `bored_isi_prefix`, character bounds, non-NUL facts, and `CharArray::full` ownership.
  - Contracts and executable C statements were preserved.

- Manual proof obligations were generated for 11 entailment witnesses.
  - Resolution: completed all witnesses in `p091_is_bored_proof_manual.v`.
  - The hardest proof was the return/spec bridge from `bored_sum_prefix len l` to `problem_91_spec l sum`, proved locally inside the witness body.

- Final symexec reported `manual proof file not updated. file open failed or file already exists.`
  - Resolution: treated as the expected preservation of an existing manual file; subsequent `coqc` of `proof_manual.v` and `goal_check.v` passed.

## Checks

- Symexec completed successfully.
- Dependency-ordered `coqc` completed through `p091_is_bored_goal_check.v`.
- `p091_is_bored_proof_manual.v` contains no `Admitted.`, no extra `Axiom`, and no helper top-level definitions.
- Runner source-integrity audit passed before cleanup.

No `contract_program_mismatch_blocker` was found.
