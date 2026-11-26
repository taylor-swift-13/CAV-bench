# Issues

- `qcp-mcp` was unavailable to annotation subagents, so annotation quality gates were static. Each accepted annotation was then checked by main-owned formal `symexec`.
- Initial loop invariant split the output buffer into prefix/suffix resources. Formal symexec failed at `output[i] = 48`; fixed by keeping `CharArray::full(output, n + 1, app(out_l, rest_l))`.
- Symexec then failed at function cleanup because the final assertion dropped live local `i`; fixed by adding `i == n`.
- VC checking found the internal min-length disjunction did not match C control flow for `na = nb`; fixed internal assertions to use `((na < nb && n == na) || (nb <= na && n == nb))` while preserving the original function `Ensure`.
- Proving scratch initially compiled against stale dependencies; after full ordered recompilation, `proof_of_p011_string_xor_entail_wit_4_2` needed two final forall subproofs, which were added.

Final status: symexec and ordered Coq compilation passed.
