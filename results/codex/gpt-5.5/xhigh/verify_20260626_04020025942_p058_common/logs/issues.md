# Issues

- Annotation initially lacked loop invariants for `contains` and `p058_common`, so symexec could not produce complete verification targets. Resolved by adding checked invariants for prefix non-membership, output-prefix construction, and array ownership splits.
- `qcp-mcp` and `rocq-mcp` were not exposed to the phase subagents. Both phases used permitted scratch-local command fallback: scratch `symexec` for annotation and scratch-local `coqc` for proof.
- Manual proof generation produced nine `Admitted` witnesses in `p058_common_proof_manual.v`. Resolved with real witness proofs only; no top-level helper lemmas, `Axiom`, or `Admitted` remain in the formal manual file.
- During scratch proving, one expensive `firstorder` attempt in the final spec proof was killed with exit code 137. Resolved by replacing it with explicit list-membership and permutation proof steps.
- Final symexec emitted `manual proof file not updated. file open failed or file already exists.` This is expected for preserving the existing manual proof file; symexec still completed successfully and all generated files compiled afterward.

No `contract_program_mismatch_blocker` was found.
