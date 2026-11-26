# Issues

## Symexec: missing primality loop invariant

- Symptom: initial symexec failed at `verify_20260630_14590028909_p127_intersection.c:72` with `Lack of assertions in some paths for the loop`.
- Cause: the `for (i = 2; i * i <= l; i++)` primality loop had no `Inv Assert`.
- Resolution: added predicate-first assertions preserving interval array resources and local read bindings, plus a loop invariant using the existing mathematical predicate `prime_prefix(i, l)`.

## Symexec: local permission reclaim on early return

- Symptom: first annotated symexec rerun failed at the early `return 0` with `Fail to Remove Memory Permission of e2`.
- Cause: the early-return assertion dropped the local bindings for `s1`, `e1`, `s2`, and `e2`.
- Resolution: kept the local read bindings in all return-path assertions. The next symexec reached the end of `p127_intersection`.

## Manual VC proofs

- Symptom: `goal_check.v` initially failed because `proof_manual.v` was empty and the interface missed 13 witness proofs.
- Resolution: proved the missing witnesses in `p127_intersection_proof_manual.v`: safety witnesses 5-8, entail witnesses 2_1-2_4/4/6, and return witnesses 1-3.
- Helper status: no common helper suffix was needed; the primality-prefix and square-bound reasoning was proved inline in witness proofs.

## References Used

- QCP docs: listed official skill files, annotation rules, spec-quality checklist, VC proving docs, and final-check docs.
- Examples: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`, `QCP_examples/QCP_demos_LLM/simple_arith/gcd.c`, `QCP_examples/QCP_demos_LLM/simple_arith/exgcd.c`, and corresponding proof examples.

Final Result: Success
