# Issues

## QCP parser rejected system headers and bool

- Symptom: initial symexec failed at `#include <stdbool.h>` with `bison: syntax error, unexpected PT_LESS`.
- Follow-up: after switching to QCP bare verification headers, QCP also rejected `bool` as a function return type.
- Resolution: used the QCP mirror convention for scalar boolean results: `int` return with `1` for true and `0` for false. The function body logic is otherwise the same cube test.

## External `abs` call needed a QCP contract

- Symptom: the original mirror called standard `abs(a)`, but QCP needs a declared function contract for calls.
- Resolution: added an external `abs` declaration with the same `Zabs` contract pattern used by `QCP_demos_LLM/simple_arith/abs.c` and `gcd.c`.

## Loop proof needed explicit cube-search invariant

- Symptom: the generated manual VCs required preserving the fact that all checked nonnegative candidates were not cubes of `Zabs(a)`.
- Resolution: added an invariant over `forall k, 0 <= k < i -> k*k*k <> Zabs(a@pre)`, plus explicit safe bounds for `Zabs(a)`. The manual proofs discharge loop preservation and successful return witness.

## Evidence

- Symexec: exact runner command completed to end after annotation changes.
- Coq final sequence: deps, goal, proof_auto, proof_manual, and goal_check all compiled in order.
- Manual audit: no `Admitted.`, `Abort.`, `Axiom`, `_split_goal_`, forbidden lemma use, or helper declarations in `p077_iscuber_proof_manual.v`.

Final Result: Success
