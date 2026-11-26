# Issues

- Initial C annotation lacked a loop invariant for the uppercase ASCII sum loop. Added a predicate-first invariant using existing specs: `sum_upper_upto`, `ascii_range`, `digit_sum_int_range`, no-NUL preservation, and `CharArray::full`.
- `qcp-mcp` was not exposed in the tool environment. The annotation quality gate was performed by `annotation-subagent` as a static `annotation-checking` review; formal validation then used the main-owned symexec command.
- Manual proof obligations were generated for six witnesses. VC checking classified all as provable; three loop-step witnesses needed local prefix-sum reasoning. `vc-proving-subagent` completed a serial fallback scratch proof because repo `scripts/` were out of runner read scope.
- No contract_program_mismatch_blocker was found. The original function contract and executable C implementation were preserved.

Final Result: Success
