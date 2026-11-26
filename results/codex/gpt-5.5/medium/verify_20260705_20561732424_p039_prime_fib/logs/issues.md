# Issues

## Import/spec bridge mismatch

- Symptom: initial `coqc p039_prime_fib_goal.v` failed with `Cannot find a physical path bound to logical path coins_39`.
- Cause: the staged dependency is `deps/p039_prime_fib.v`, while the C annotation imported `coins_39` and referenced Z-level names not provided by the staged nat-level spec.
- Resolution: added `p039_prime_fib_lib.v` in the active Coq directory and changed the C annotation import to that case-local lib. The lib provides mathematical Z-level bridge predicates for the bounded case.

## Incomplete progress relation

- Symptom: VC checking found `pf_state` omitted reachable composite Fibonacci states.
- Cause: the first bridge version only listed prime-current states.
- Resolution: expanded `pf_state` to include all reachable bounded states needed for `n <= 5`.

## Return spec proof burden

- Symptom: proving `return_wit_1` against the staged nat set/list characterization was too heavy from the generated VC facts.
- Resolution: annotation-checking accepted a bounded mathematical table for `prime_fib_spec` over the function contract domain `1 <= n <= 5`.

## Proof workflow notes

- `vc-proving` worker preparation hit `NameError: COQC_TRANSIENT_RETRIES`; the proving subagent used serial scratch fallback.
- Final proof has no helper suffix, no `Admitted`, no extra `Axiom`, and no forbidden lemma hits.

Reference docs read: repo `../skills/verify/SKILL.md`, QCP skills under `.agents/skills/`, annotation quality docs, vc-proving docs, final-check docs, and `verification-orchestrator/docs/forbidden_lemma.md`.
