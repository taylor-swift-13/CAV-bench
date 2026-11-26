# Issues

- Annotation gap: initial staged C lacked a loop invariant for the `mm-dd-yyyy` format scan. Added a checked invariant exposing `date_prefix_valid(i, l)`, `len == 10`, preserved non-NUL facts, and `CharArray::full`.
- Import gap: generated goals need `ascii_range` from `string_bridge`; added `/*@ Import Coq Require Import string_bridge */`.
- Proof obligations: formal symexec generated manual VCs for safety, loop entailments, and return specs. These were discharged in `p124_valid_date_proof_manual.v` with proof-local bridge reasoning; no top-level helper lemmas or new axioms were added.
- Environment issue: one stale compiled `string_bridge.vo` from another CAV workspace conflicted with the prompt's `-R examples` load path. It was quarantined as a compiled artifact under this case's `.tmp` during validation and removed during cleanup.
- Cleanup limitation: normal scratch/probe files and `.aux` files were removed. The execution environment continued to recreate sandbox-owned `logs/.tmp/.agents`, `logs/.tmp/.codex`, and `logs/.tmp/codex-bwrap-synthetic-mount-targets-1000` mount/cache residues; these are not proof artifacts.

References used: `QCP_examples/QCP_demos_LLM/kmp_rel.c`, `SeparationLogic/examples/QCP_demos_LLM/char_array_strategy_proof.v`, and QCP official skill docs requested in the prompt.

Final Result: Success
