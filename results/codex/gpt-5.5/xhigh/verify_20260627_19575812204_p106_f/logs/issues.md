# Issues

## Resolved

- Annotation initially lacked a loop invariant. Added a predicate-first invariant for the initialized prefix `sublist(0, i, f_seq(n0))`, remaining `undef_seg`, running values `s == triangular(i)` and `p == factorial(i)`, and next-step range facts from `f_seq_int_range`.
- `qcp-mcp` was not exposed to the annotation subagent. The annotation round used scratch-only symexec fallback and then main ran the official symexec successfully on the formal C.
- The runner prompt forbids reading repo `scripts/`, so `vc-proving-subagent` recorded the default script pipeline as unavailable and used serial scratch-local `coqc` fallback.
- One main-owned `proof_manual` compile was mistyped with an invalid load-path flag and failed immediately. Reran with the exact prompt command; it passed.
- Cleanup removed the case `.tmp` proof/symexec scratch and all Coq `.aux` files. A sandbox-created `logs/.tmp` mount remained busy (`.agents` / `.codex` bind mounts), so it could not be deleted from inside this running agent session.

## Final Checks

- Official symexec: passed.
- Dependency-ordered `coqc`: dep, goal, proof_auto, proof_manual, and goal_check all passed.
- Manual proof review: no `Admitted.`, `Axiom`, or forbidden top-level `Definition` / `Fixpoint` / `Inductive` / `Notation`.
- No contract/program mismatch blocker found.
