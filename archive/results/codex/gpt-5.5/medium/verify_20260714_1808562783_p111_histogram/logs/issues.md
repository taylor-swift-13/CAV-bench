# Issues

## Missing loop annotations

- Symptom: canonical symexec initially failed at the first `for` loop with `Lack of assertions in some paths for the loop`.
- Path: `QCP_examples/CAV/verify_20260714_1808562783_p111_histogram/verify_20260714_1808562783_p111_histogram.c`.
- Resolution: added invariants for count-table initialization, input scan state, and output-prefix construction. The invariants use the staged mathematical predicates `problem_111_scan_state_z` and `problem_111_output_prefix_z` from `deps/p111_histogram.v`.

## Uninitialized local permission for `ch`

- Symptom: symexec rejected the output loop because `ch` was not represented before `for (ch = 0; ...)`.
- Resolution: preserved the original executable C and added `undef_data_at(&ch, int)` in the assertion immediately after `int ch;`.

## Local Coq environment caveat

- Symexec completed successfully with the exact command from the prompt.
- `proof_manual.v` is empty and has no manual obligations.
- Local raw `coqc` diagnosis was obstructed by workspace artifacts outside this active case: a stale unrelated `ground_truth_p111_histogram/p111_histogram.vo` conflicts with the active bare dep name, and shared `SimpleC.EE.QCP_demos_LLM` strategy `.vo` files are not prebuilt in this sandbox. No unrelated workspace files were modified.

Final Result: Success
