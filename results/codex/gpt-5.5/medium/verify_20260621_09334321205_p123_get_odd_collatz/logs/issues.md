# Issues

- Initial symexec failed at the `while` loop with `Lack of assertions in some paths for the loop`.
  - Fix: added predicate-first loop annotations preserving the original contract and implementation.
  - Key invariant: initialized `data` prefix is represented by `output_l`, with `odd_collatz_prefix(n@pre, n, output_l)` and split `IntArray::seg` / `IntArray::undef_seg` resources.
- First annotation attempt used `->` implication in a C assertion; QCP parsed it as a C member arrow.
  - Fix: replaced the implication with the direct invariant fact `output_size < 1024`.
- Symexec initially preserved an empty existing manual file, so `goal_check.v` reported missing manual witness fields.
  - Fix: preserved the empty file under case `.tmp`, regenerated the manual skeleton, and proved all generated manual obligations.
- `qcp-mcp` was unavailable to the annotation subagent.
  - Mitigation: used the official `symexec` command as the validation gate and iterated until symbolic execution reached the function end.
- `vc-proving-subagent` exceeded the 600s long-round threshold during scratch proof search.
  - Outcome: completed successfully and returned proved scratch witnesses; main integrated helper reasoning as local assertions inside `return_wit_1`, avoiding any new formal helper file.

Reference material used: QCP skill docs listed in the prompt, `QCP_examples/QCP_demos_LLM/sortArray.c`, `sortArray2.c`, `sortArray3.c`, and `tutorial/T8-function-call.md`.

Final Result: Success
