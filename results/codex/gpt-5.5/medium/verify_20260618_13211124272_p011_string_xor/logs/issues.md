# Issues

- Initial symexec failed because the loop had no invariant.
- The first invariant was too weak for the postcondition min-length relation; it was strengthened with an internal min fact.
- The strict internal min branch did not match the C `else` branch on equal lengths, so the loop invariant was corrected to use the non-strict internal relation.
- The loop invariant originally preserved input arrays at local pointer variables instead of pre-state parameter pointers; it now carries `a == a@pre`, `b == b@pre` and owns `CharArray::full(a@pre, ...)`, `CharArray::full(b@pre, ...)`.
- `proof_auto.v` regenerated a proof for `entail_wit_1_2`; the duplicate manual proof was removed.
- `logs/.tmp/.agents` and `logs/.tmp/.codex` are busy sandbox mount points in this session and could not be removed by file cleanup. All normal case `.tmp` scratch and Coq build artifacts were removed.

No contract/program semantic mismatch was found.

Final Result: Success
