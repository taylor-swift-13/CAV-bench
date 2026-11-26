# Issues

## Annotation

- Initial symexec failed at `verify_20260620_19101920260_p094_skjkasdkd.c:49` with `Lack of assertions in some paths for the loop`.
- Root cause: the outer prime scan, inner divisor scan, and digit-sum loop had no loop invariants.
- Fix: added predicate-first invariants using existing spec predicates: `largest_prime_prefix`, `prime_scan_state`, and `digit_sum_state`. No spec/deps changes were needed.

## Manual Proof

- After first successful symexec, `p094_skjkasdkd_proof_manual.v` was zero bytes because symexec preserved a pre-existing empty manual file.
- Fix: backed up the generated targets under the active Coq `.tmp`, removed the empty stale manual, and reran symexec to generate the manual witness skeleton.
- Manual proof obligations were discharged in `p094_skjkasdkd_proof_manual.v`. A first proving round solved 12 witnesses and a re-entry round completed the remaining 4 using local proof assertions only.

## Final Check

- `symexec` completed successfully on the final annotated C.
- Dependency-ordered `coqc` passed for the staged dep, goal, proof_auto, proof_manual, and goal_check files.
- Review found no `Admitted` or extra `Axiom` in `p094_skjkasdkd_proof_manual.v` or the staged spec dependency.
- Phase scratch, `.aux`, `.vo`, `.glob`, `.vok`, and `.vos` artifacts created during checking were removed.
