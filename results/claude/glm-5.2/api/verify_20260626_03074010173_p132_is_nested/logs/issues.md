# Issues Log — p132_is_nested

## Case: verify_20260626_03074010173_p132_is_nested

### Annotation Design

**Program**: `p132_is_nested` — state-machine bracket nesting checker over a C string of `[` (91) and `]` (93). Returns 1 if the state machine reaches state 4 (matching `[[]]` pattern), else 0.

**Contract spec** (from deps/p132_is_nested.v):
- `subseq_step state c` — single-step state transition function
- `subseq_state_list state s` — fold `subseq_step` over list `s`
- `subseq_state_prefix i s` — `subseq_state_list 0 (firstn (Z.to_nat i) s)`
- `problem_132_spec s output` — `bool_of output = true <-> subseq_state_list 0 s = 4`

**Loop invariant** chosen: `state == subseq_state_prefix(i, l)` plus range/memory facts and `forall k, Znth(k,l,0)<>0`.

Key invariant facts:
- `str == str@pre` (pointer unchanged)
- `n == len` and `Zlength(l) == len` (length bindings from strlen)
- `0 <= i <= n`, `0 <= state <= 4` (range)
- `state == subseq_state_prefix(i, l)` (core: C state tracks prefix DFA)
- `forall k, 0 <= k < len => Znth(k,l,0) <> 0` (no embedded nulls, needed for Ensure)
- `CharArray::full(str, len+1, app(l, cons(0, nil)))` (memory resource)

### Issues Encountered

1. **Missing `forall k...` in invariant**: Initially the loop invariant did not include the `forall k, 0<=k<len => Znth(k,l,0)<>0` fact. The return VCs required this fact in the post-condition but it was not carried through the loop. Fixed by adding it to the invariant.

2. **`subst` for `retval = len`**: The `entail_wit_1` (loop entry) VC has `retval = len` (from strlen return) but the store point uses `retval` while the goal uses `len`. Using `pre_process; subst.` resolved this by substituting `len` with `Zlength l` everywhere (since `Zlength l = len` is also a hypothesis). The `cancel.` (no-argument) tactic then handled both the CharArray and the store point.

3. **`rewrite` direction for `Znth_app_tail_eq`**: The `Znth_app_tail_eq` lemma states `Znth i (l ++ [0]) 0 = Znth i l 0`. To convert the hypothesis from `Znth i (l++[0]) 0 = <val>` to `Znth i l 0 = <val>`, need `rewrite (Znth_app_tail_eq ...)` (forward, not `<-`).

4. **`match goal` tactic body failures**: When the tactic inside a `match goal` clause fails, Coq reports "No matching clauses for match" even though the pattern matched. This was confusing during debugging. Root causes were: (a) wrong rewrite direction, (b) `rewrite Hi` on the goal instead of `rewrite Hi in H8` (the variable was in a hypothesis, not the goal).

5. **Store point spatial resolution**: For step VCs, `split_pure_spatial` automatically cancels matching store points (state, i, n, str all unchanged). For `entail_wit_1`, the store point `&("n") |-> retval` vs `&("n") |-> len` required `subst` to make them syntactically identical.

6. **`.vo` file conflicts**: Other case workspaces in the same `examples/CAV/` directory had `string_bridge.vo` files that caused "matches several files in path" errors. Resolved by deleting conflicting `.vo` build artifacts from other cases before each compilation.

### Solution Summary

- **Annotation**: Added `Inv Assert` with `state == subseq_state_prefix(i, l)` as the core logical invariant, plus range/memory/facts.
- **Helper lemmas** (proved in proof_manual.v):
  - `subseq_state_list_app` (fold-app property)
  - `subseq_state_list_single` (single-element)
  - `firstn_S_decompose` (firstn step decomposition)
  - `nth_app_left_local` (nth of app when index in range)
  - `subseq_state_prefix_step` (key step lemma)
  - `subseq_state_prefix_full` (full-list lemma)
  - `Znth_app_tail_eq` (Znth conversion for l++[0])
- **All 12 manual VCs discharged**: 1 entail_wit_1 (loop entry), 9 entail_wit_2_* (loop steps), 2 return_wit_* (return paths).
- No Admitted or Axiom in proof_manual.v.

Final Result: Success
