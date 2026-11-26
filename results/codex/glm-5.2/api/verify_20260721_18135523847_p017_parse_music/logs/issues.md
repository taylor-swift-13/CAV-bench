# Issues Log — p017_parse_music

## Case
- Target function: `p017_parse_music`
- Verification mode: direct proof (separation logic)
- Workspace: `verify_20260721_18135523847_p017_parse_music`

## Issue 1 — Return VCs require `out <> 0` not present in loop invariant

### Symptom
After all 12 step VCs (`entail_wit_2_1` through `entail_wit_2_12`) and `entail_wit_1` compiled
successfully, the 4 return VCs (`return_wit_1` through `return_wit_4`) failed with
"Attempt to save an incomplete proof (there are remaining open goals)."

### Root cause
The function `p017_parse_music` returns `out` (an `IntArray *` allocated by
`malloc_int_array_struct()`). The function's `Ensure` clause requires `__return != 0`.
At the return point, `__return == out`, so the return VCs need to prove `out <> 0`.

However, the loop invariant did not carry `out != 0`. The fact `out != 0` originates from
`malloc_int_array_struct()`'s contract (`Ensure __return != 0`) and is available before the
loop (visible in `entail_wit_1`'s precondition as `retval <> 0`), but it was not propagated
into the `Inv Assert`. Consequently, after `entailer!` consumed the spatial resources to
match the conclusion, the pure goal `out <> 0` remained with no supporting hypothesis.

### Fix
Added `out != 0 &&` to the loop invariant's pure facts in the annotated C file
(after `0 <= sz && sz <= i &&`, before the spatial resources).

This is the same pattern used in `QCP_examples/QCP_demos_LLM/sll_auto.c`, where
`sll_copy` carries `t != 0` in its `Inv Assert` to discharge the return-point `<> 0`
obligation.

### Secondary fix — return VC proof structure
After re-running symexec with the updated invariant, `out <> 0` appears in both the
precondition and conclusion of each return VC. The first `entailer!` (after `Exists`)
now discharges `out <> 0` automatically, leaving only:
- return_wit_1/2/3: 2 goals (spec + size) — removed the extra `- entailer!.` bullet
- return_wit_4: 1 goal (spec) — removed the extra `- entailer!.` bullet

## Issue 2 — Step VC `Zlength(l) == len` missing from invariant (from prior work)

### Symptom
`prove_step_pre` (used by `subst_znth` via `Znth_app1_cons`) failed because
`Zlength l = len` was not in the invariant, so `app_Znth1`'s side condition
`0 <= i < Zlength l` could not be discharged.

### Fix (prior agent)
Added `Zlength(l) == len &&` to the loop invariant. This was already in place when
this session started.

## Reference cases consulted
- `QCP_examples/QCP_demos_LLM/sll_auto.c` — `t != 0` in `Inv Assert` for return `<> 0`
- `SeparationLogic/examples/QCP_demos_LLM/sll_auto_goal.v` — `sll_copy_return_wit_1` has `t <> 0` in precondition
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md` — local variable binding and `@pre` bridge patterns
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md` — `entailer!`, `Exists`, `pre_process` usage

## Final state
- All 17 manual VCs (1 entail_wit_1 + 12 entail_wit_2_* + 4 return_wit_*) proven
- Full coqc compilation chain passes: deps → lib → goal → proof_auto → proof_manual → goal_check
- No `Admitted` or extra `Axiom` in `proof_manual.v` or `p017_parse_music_lib.v`
- `proof_manual.v` contains only witness theorem proofs + `Ltac` tactic definitions
- No residual `.tmp` or `.aux` files

Final Result: Success
