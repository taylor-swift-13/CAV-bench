# Issues

- Initial loop invariant attempts using function ghost variables directly in `CharArray::full` failed during symexec parsing (`Expected C expression`, first on `n`, then on `l`). Resolved by using invariant-local existentials `m l0` and bridge facts `m == n`, `l0 == l`.
- The first generated return VC was not provable because the invariant had lost the connection to the function contract variables. Resolved by adding the bridge facts above and regenerating VCs.
- Manual proof initially used wrong generated hypothesis numbers for the length/precondition facts. Resolved in `p023_strlen_proof_manual.v`.
- `qcp-mcp` was not exposed in this runtime; validation used the prescribed QCP `symexec` and dependency-ordered `coqc` final-check sequence.

References used: `QCP_examples/QCP_demos_LLM/kmp_rel.c`, `QCP_examples/QCP_demos_LLM/chars.c`, `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`, `SeparationLogic/examples/QCP_demos_LLM/char_array_strategy_proof.v`.

Final Result: Success
