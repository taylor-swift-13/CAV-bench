# Issues

- Initial symexec failed at the main loop with `Lack of assertions in some paths for the loop`.
  - Resolution: added a predicate-first loop invariant preserving `largest_smallest_prefix(i, input_l, maxneg, minpos)`, pre-state bridges, bounds, `problem_136_pre(input_l)`, and `IntArray::full(lst, lst_size, input_l)`.
- The active `p136_largest_smallest_integers_proof_manual.v` was initially empty, so symexec preserved it and did not emit the manual skeleton.
  - Resolution: backed up the empty file under the case Coq `.tmp`, regenerated the official manual skeleton, and proved all nine manual witness lemmas.
- A compile attempt failed after chaining multiple `cd SeparationLogic && coqc ...` commands in one shell, causing nested relative paths.
  - Resolution: reran the dependency-ordered QCP compile sequence with each compile isolated in its own subshell; all steps passed.
- Reference cases read: `QCP_examples/QCP_demos_LLM/array_cases.c`, `QCP_examples/QCP_demos_LLM/array_auto.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`, `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`, and `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`.
- Cleanup note: case Coq `.tmp` and `.aux` artifacts were removed. The execution environment recreates sandbox mount entries under `logs/.tmp` during shell commands; no deliverable probe or proof files were left there by the verification work.

Final Result: Success
