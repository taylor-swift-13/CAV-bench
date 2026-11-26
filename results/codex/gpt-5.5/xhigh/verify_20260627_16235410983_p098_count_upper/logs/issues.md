# Issues

- Annotation gap: the staged C lacked the loop invariant needed to connect the running count with the mathematical spec. Added a predicate-first invariant tracking `count == count_upper_even_upto(i, l)`, the full `CharArray::full` resource, nonzero string facts, ASCII range, and pre-state bridges.
- Manual VC obligations: symexec generated nine manual witnesses. They were proved in `p098_count_upper_proof_manual.v` with local proof facts only; no top-level helper lemmas, `Admitted`, or `Axiom` were added.
- Tool boundary: `qcp-mcp` was not available as a callable tool, so annotation scratch checking used scratch-only `linux-binary/symexec`. The runner prompt also forbade repo `scripts/`, so `vc-proving-subagent` used serial fallback on proving scratch.
- Cleanup note: active case `.tmp` scratch and Coq `.aux` files were removed. `logs/.tmp` contains sandbox-owned mount directories (`.agents`, `.codex`, synthetic mount targets) that reported `Device or resource busy`; no case proof artifacts remain there.

Final status: all required symexec and ordered `coqc` checks passed.
