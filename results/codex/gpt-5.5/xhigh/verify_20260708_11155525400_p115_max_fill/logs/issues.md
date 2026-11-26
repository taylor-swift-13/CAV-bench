# Issues

- Annotation qcp-mcp gate could not be satisfied because no qcp-mcp tool was exposed in this session. The annotation-subagent validated the candidate with direct QCP `symexec`, which reached file end; main then ran the formal prompt symexec successfully on the active C.
- First vc-proving subagent failed before doing work due model capacity. The phase was reopened with the same fixed role.
- VC proving required three rounds. The final blocker was the pure bridge from `trips_prefix_z rows (Zlength rows) capacity` to `problem_115_spec_z`; it was discharged locally inside `proof_of_max_fill_entail_wit_8`, with no helper migration.

References used: `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`, `SeparationLogic/examples/QCP_demos_LLM/two_d_int_ptr_array_proof_manual.v`, and `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`.

No contract/program mismatch was found.
