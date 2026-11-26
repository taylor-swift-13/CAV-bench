# Issues

## Resolved

- Missing loop annotation in `p078_hex_key`: added a predicate-first invariant for the character scan, tracking `out == count_prime_hex_upto(i, l)` while preserving `CharArray::full` ownership and bounds/nonzero facts. Symexec then reached the end of `p078_hex_key`.
- Manual VC obligations: generated `p078_hex_key_proof_manual.v` contained 9 admitted entailment witnesses. The VC phases classified them as proofable and replaced all admissions with direct witness proofs using only local facts inside proofs.
- Coq load-path conflict: compiling `deps/p078_hex_key.v` initially failed because an unrelated CAV workspace had a stale compiled bare module `string_bridge.vo`. The stale generated artifacts were reversibly moved to `/tmp/qcp-stale-coq-artifacts-p078`; no source `.v` file was changed.

## Notes

- `qcp-mcp` and `rocq-mcp` were not exposed in this session. Annotation checking and proving subagents used the documented phase structure, with executable validation performed by `symexec` and `coqc`.
- No contract/program mismatch was found.
