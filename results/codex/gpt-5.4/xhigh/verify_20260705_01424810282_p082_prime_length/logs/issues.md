# issues.md

## Resolved Issues

1. `qcp-mcp` / `rocq-mcp` were not available in this environment.
   - Evidence: `command -v qcp-mcp` and `command -v rocq-mcp` returned no path.
   - Resolution: used the repo/QCP phase flow with subagent analysis fallback, then validated on the main thread with `symexec`, `coqc`, and direct proof-state inspection.

2. The staged C file had no loop invariant for the divisor loop, so the case started without generated Coq artifacts.
   - Resolution: added a predicate-first invariant using the existing deps predicate `prime_prefix(i, n)` and regenerated the case with `linux-binary/symexec`.

3. The generated manual burden was six witness lemmas in `p082_prime_length_proof_manual.v`.
   - Resolution: `vc-checking` judged all six witnesses proofable without helper lemmas or annotation rollback.

4. Repeated vc-proving worker rounds stalled on proof-script shaping, not on VC semantics.
   - Blockers encountered:
     - `entail_wit_1` needed `subst retval` before spatial cancellation because the pre-state resource was `&( "n") |-> retval` while the post-state expected `&( "n") |-> len`.
     - `entail_wit_2` needed direct use of the step hypothesis rather than brittle `match goal` tactics.
     - `return_wit_1` needed nonlinear arithmetic (`nia`) for `d * d <= len < i * i -> d < i`.
     - `return_wit_2` needed both sides normalized through `Z.rem_mod_nonneg`.
   - Resolution: used scratch/manual proof attempts plus `coqtop` probes to inspect the exact post-`pre_process` contexts, then rewrote the final manual proofs directly in the active mirror.

## Reference Material Actually Used

- `QCP_examples/LLM_bench/Engineering/string/strlen.c`
- `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/gcd.c`

## Final Check Outcome

- `symexec`: passed on `QCP_examples/CAV/verify_20260705_01424810282_p082_prime_length/verify_20260705_01424810282_p082_prime_length.c`
- ordered `coqc`: passed for
  - `deps/p082_prime_length.v`
  - `p082_prime_length_goal.v`
  - `p082_prime_length_proof_auto.v`
  - `p082_prime_length_proof_manual.v`
  - `p082_prime_length_goal_check.v`
- hand-written audit:
  - no `Admitted` in `p082_prime_length_proof_manual.v`
  - no extra `Axiom` in `p082_prime_length_proof_manual.v` or deps spec
  - `p082_prime_length_proof_manual.v` contains only witness lemmas
- cleanup:
  - removed case `.tmp` scratch contents
  - removed case `.aux` files

Final Result: Success
