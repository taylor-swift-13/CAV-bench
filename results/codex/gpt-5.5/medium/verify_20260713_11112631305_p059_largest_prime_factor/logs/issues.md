# Issues

## Blocker

- `contract_program_mismatch_blocker`: the runner source-integrity audit treats the original standard C includes as part of the preserved executable token stream, but the prescribed QCP symexec command cannot parse the first preserved angle-bracket include.
- Failure gate: symexec on the active annotated C.
- Active C path: `QCP_examples/CAV/verify_20260713_11112631305_p059_largest_prime_factor/verify_20260713_11112631305_p059_largest_prime_factor.c`
- Required command input: the active C path above.
- Key error with preserved source:
  - `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT ...:1:10`
- A temporary local experiment showed that removing unused standard includes lets symexec generate an empty-VC case, but the active case audit wrapper then reports `executable C changed after stripping comments/QCP annotations`. That edit was reverted.
- Because the original executable form must be preserved and the exact symexec input is fixed to the active C, this cannot be repaired by annotations or manual proofs. It needs the Contract/user/runner decision to either allow normalizing unused system includes for QCP, provide a parser-compatible staged C, or change the audit expectation.

## Audit Notes

- Read CAV verify skill and QCP workflow rules from the installed read-only QCP skill tree.
- Relevant docs read: annotation rules, predicate-first annotation, builtin array/string support, array predicate selection, spec quality checklist, VC proving tactic docs, final-check docs, and forbidden lemma list.
- Stale generated target `.v` files from the temporary include-stripped experiment were removed after restoring the preserved active C.

Final Result: Fail
