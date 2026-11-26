# Issues

- Symexec initially failed with `Lack of assertions in some paths for the loop` at the Fibonacci `for` loop.
  - Resolution: added a predicate-first loop invariant recording the rolling-variable math state: `a = fib_seq(i-2)`, `b = fib_seq(i-1)`, bounds for `i`, pre-state bridge `n == n@pre`, and the existing `fib_step_int_range` arithmetic-safety assumption.
- A first full-assertion invariant attempt caused local resource mismatch for local variable `c` at loop scope exit.
  - Resolution: used a partial `Inv` invariant rather than a full `Inv Assert`, letting QCP keep the local variable stores while exposing the required pure mathematical state.
- Manual VCs remained for loop addition safety, loop invariant preservation, and return specification.
  - Resolution: proved them in `p055_fib_proof_manual.v` using the staged spec lemmas `fib_seq_step`, `problem_55_spec_of_fib_seq`, and the existing store-to-undef lemma for local `c`.

## Reference examples read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `QCP_examples/QCP_demos_human/sum.c`
- `SeparationLogic/examples/QCP_demos_human/sum_proof_manual.v`

## Final audit

- Required audit script: `examples/CAV/verify_20260617_13043811641_p055_fib/run_audit.sh`
- Result: success (`[audit] SUCCESS`).
