# Issues

## Resolved

- Symexec initially failed at the loop body with:
  `cannot find the program variable next(...) in assertion`.
  Cause: the full loop invariant preserved the FibFib pure state but dropped the uninitialized local stack slot for `next`.
  Fix: added `has_permission(&next)` to the loop invariant while preserving the executable C and function contract.

- The generated manual file existed as an empty file, so symexec reported:
  `Warning: manual proof file not updated. file open failed or file already exists.`
  Fix: filled `p063_fibfib_proof_manual.v` with the six required manual witness proofs only.

## References Used

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_goal.v`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_proof_manual.v`

## Final Status

- Annotation/spec checking: passed; no staged spec dependency changes.
- VC checking: all six manual witnesses proofable; no helper lemmas needed.
- VC proving: completed; official manual has only witness proofs, no helpers.
- Final check: symexec and dependency-ordered `coqc` sequence passed.
- Cleanup: case `.tmp` scratch and Coq `.aux` files were removed. Two sandbox bind-mount entries under `logs/.tmp` reported `Device or resource busy`; they are not verification scratch artifacts.
