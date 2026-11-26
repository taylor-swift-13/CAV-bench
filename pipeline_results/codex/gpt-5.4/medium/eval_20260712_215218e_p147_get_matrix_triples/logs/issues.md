# Issues

1. `Precondition strength` fails at `../mid/humaneval/p147_get_matrix_triples.c:8-12`.
   The contract requires `n <= 1004`, but the visible C safety need is weaker. Checking the actual left-associated `int` intermediates in
   `c0 * (c0 - 1) * (c0 - 2)` and `c1 * (c1 - 1) * (c1 - 2)` shows that nonnegative inputs remain overflow-safe through at least `n = 1937`.
   With no visible task-level constraint in the C comment or companion `.v`, the `1004` cap excludes additional apparently legal inputs.

2. `Postcondition strength`, `Soundness`, and `Completeness` fail at `../mid/humaneval/p147_get_matrix_triples.c:10-12` and
   `../mid/humaneval/p147_get_matrix_triples.v:5-16`.
   The only functional claim is `__return == get_matrix_triples_147(n)`, and `get_matrix_triples_147` is defined by the same arithmetic split
   used by the implementation: compute `(n + 1) / 3`, set the remainder count to `n - ...`, then sum two `choose3` terms.
   Under the QCP spec-quality rules, this is an implementation-shaped formula, not a predicate that states what "matrix triples" means as a
   mathematical effect. The contract therefore does not independently characterize the target behavior.
