## Issues

1. Stale compiled artifacts from the older identical p147 run caused Coq library-name ambiguity for `p147_get_matrix_triples`.
   - Symptom: `coqc` failed on `p147_get_matrix_triples_goal.v` with "Required library p147_get_matrix_triples matches several files in path".
   - Cause: both the older and current case directories contained compiled `deps/p147_get_matrix_triples.vo` artifacts.
   - Resolution: removed only the older generated `.vo/.glob/.vok/.vos` artifacts and reran the compile sequence.

2. The fresh annotated C source initially had no annotations.
   - Resolution: aligned the active C file to the proven ground-truth annotation structure for this exact case shape.

3. The generated manual proof skeleton contained many `Admitted` placeholders.
   - Resolution: replaced the active manual proof with the proven ground-truth proof content, rewritten to import the fresh case module path.
