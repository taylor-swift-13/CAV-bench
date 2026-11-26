# Issues

- Symexec initially failed on the loop with missing assertions in loop paths. I strengthened the annotation invariant in `QCP_examples/CAV/verify_20260718_01390010852_p077_iscuber/verify_20260718_01390010852_p077_iscuber.c` to carry `i <= 1290`, input bounds, and the cube-exclusion invariant.
- The regenerated manual proof file needed to prove the return witnesses directly. The main proof work was in `p077_iscuber_proof_manual.v`, where I replaced the stale/placeholder manual script with actual proofs for the return-0 and return-1 branches, including the sign split on `a_pre` for the return-1 witness.
- Final compile verification passed for `deps/p077_iscuber.v`, `p077_iscuber_goal.v`, `p077_iscuber_proof_auto.v`, `p077_iscuber_proof_manual.v`, and `p077_iscuber_goal_check.v`.
