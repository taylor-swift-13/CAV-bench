# Issues — p016_count_distinct_characters

Target function: `p016_count_distinct_characters` (count distinct characters case-insensitively).
Contract fixed by deps: `problem_16_spec(l, ret) := ret = Zlength (collect_lower [] l)`.
External predicates used (from `deps/p016_count_distinct_characters.v`, read-only):
`count_distinct_lower_upto`, `lower_seen_state`, `lower`, `problem_16_spec`, `ascii_range`.

## 1. Missing loop invariants (annotation)
- Symptom: the staged C only had function `Require`/`Ensure`; the two nested `for` loops had no `Inv Assert`, so symexec could not close the loops.
- Fix: added predicate-first loop invariants using the case's own external predicates:
  - Outer loop: `count == count_distinct_lower_upto(i, l)` with `0 <= count <= i`, `0 <= i <= len`.
  - Inner loop: `lower_seen_state(j, i, l, c, seen)` with `0 <= j <= i`, carrying the outer semantic fact.
- These are the intended predicates (`count_distinct_lower_upto`, `lower_seen_state` are declared exactly for these loops).

## 2. Length fact for array reads
- `str[i]` / `str[j]` reads and `Znth i (app l [0]) 0 = Znth i l 0` need `0 <= i < Zlength l`.
- The inner/maintenance VC preconditions did not otherwise expose `Zlength l = len`.
- Fix: added `Zlength(l) == len` to both `Inv Assert`s. Re-ran symexec (manual proof file preserved automatically). Every VC now carries the length fact; array-index bridging uses `app_Znth1`.

## 3. Coq scope conflict on `++`
- Symptom: helper lemma `sublist 0 (i+1) l = sublist 0 i l ++ [Znth i l 0]` failed with
  "expected type string" because the proof_manual header opens `string_scope`, so `++` bound to `String.append`.
- Fix: annotated the list appends with `%list` in `sublist0_snoc` and `collect_lower_snoc`.

## 4. ListLib lemma instantiation
- `Znth_sublist0`, `sublist_single`, `sublist_self` take the default element `d` (or the equation direction) explicitly.
- Fix: used `apply Znth_sublist0` (unification), `sublist_single 0 i l`, and `sublist_self l len (eq_sym Hlen)`.

## 5. Entailment pure-goal ordering
- Symptom: fixed-order `dump_pre_spatial; lia`/`rewrite` bullets mismatched the actual pure-subgoal order left by `split_pures`.
- Fix: used the order-independent combinator
  `split_pures; dump_pre_spatial; solve [ lia | assumption | <case-specific> ].`

## Core mathematical development (all proved, no Admitted)
Helper lemmas placed in `*_proof_manual.v` (same pattern as `QCP_demos_LLM/sortArray2_proof_manual.v`,
which likewise carries helper `Fixpoint`/`Lemma`s in the manual file; deps here are read-only so no writable lib exists):
- `lower_upper/lower_low/lower_high`: value of `lower` per the `if (c>=65 && c<=90) c+=32` branch.
- `mem_zb_true_iff_In`, `In_add_unique`, `collect_lower_In`, `collect_lower_snoc`,
  `length_add_unique_true/false`: list/set semantics of `collect_lower`/`add_unique`/`mem_zb`.
- `In_sublist0_iff`, `sublist0_snoc`: bridge between `sublist 0 i l` membership and indices `[0,i)`.
- `mem_lower_sublist_iff`: `mem_zb (lower (Znth i l 0)) (collect_lower [] (sublist 0 i l)) = true`
  iff some earlier index has the same lowercase value.
- `count_step_fresh` / `count_step_dup`:
  `count_distinct_lower_upto (i+1) l = count_distinct_lower_upto i l + (1 or 0)` depending on freshness.
- `count_distinct_lower_upto_0`, `count_distinct_lower_upto_full` (= `Zlength (collect_lower [] l)`).
- `lower_seen_state_eq/neq`, `lss_fresh_bound`, `lss_dup_bound`: inner-loop state maintenance and exit extraction.

## Result
symexec OK; dependency-ordered coqc (deps → goal → proof_auto → proof_manual → goal_check) all compile.
13 manual VCs discharged with real proofs; `goal_check.v` compiles. No `Admitted`, no added `Axiom`.
Original executable program and both function contracts preserved (only `Inv Assert` annotations added).
