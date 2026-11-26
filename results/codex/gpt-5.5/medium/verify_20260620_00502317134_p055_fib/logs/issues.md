# p055_fib Verification Issues

Resolved issues:

- Initial symexec failed because the `for` loop had no invariant. Added a loop invariant tying `a` and `b` to `fib_seq (i - 2)` and `fib_seq (i - 1)`.
- Symexec then reported missing permission for local `c` at the loop body assignment. Added `has_permission(&c)` to the loop invariant.
- `goal_check.v` reported missing manual witnesses after generation. Added real manual proofs for:
  - `proof_of_p055_fib_safety_wit_4`
  - `proof_of_p055_fib_entail_wit_1`
  - `proof_of_p055_fib_entail_wit_2`
  - `proof_of_p055_fib_return_wit_1`

Proof notes:

- The overflow witness uses `fib_step_int_range`.
- The loop-step witness uses `store_int_undef_store_int` for the `c` cell and `fib_seq_step` for Fibonacci preservation.
- The return witness unfolds `problem_55_spec` and uses the exit facts `i > n` and `i <= n + 1`.

Cleanup note:

- Active Coq `.tmp` and `.aux` artifacts were removed.
- `logs/.tmp` still contains busy sandbox mount directories (`.agents`, `.codex`, and synthetic mount targets) that cannot be removed from this running sandbox; they are runner/session-owned, not case proof artifacts.
