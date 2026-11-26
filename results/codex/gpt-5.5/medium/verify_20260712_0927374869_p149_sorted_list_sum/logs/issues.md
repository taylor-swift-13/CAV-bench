# Issues

- Annotation: the original C file had no loop invariant for the filtering loop. Added predicate-first invariants/assertions using the staged mathematical predicates from `deps/p149_sorted_list_sum.v`, especially `filter_even_state_149`, `filter_even_step_take_149`, `filter_even_step_keep_149`, and the final sorted-prefix bridge.
- Proof: generated manual obligations required proved list/string/filter helper facts. These were proved in `p149_sorted_list_sum_proof_manual.v` and used to discharge all manual witnesses.
- Environment: Coq initially found stale compiled bare-library artifacts for `p149_sorted_list_sum` in other CAV workspaces. Removed only generated `.vo`-family artifacts from those non-active workspaces so the active `-Q .../deps ''` path resolves unambiguously.
- Cleanup limitation: active case `.aux` files and Coq `.tmp` proof scratch were removed. `logs/.tmp` contains live sandbox mount entries that report `Device or resource busy` from inside the sandbox; no proof or source artifacts remain there.

Final Result: Success
