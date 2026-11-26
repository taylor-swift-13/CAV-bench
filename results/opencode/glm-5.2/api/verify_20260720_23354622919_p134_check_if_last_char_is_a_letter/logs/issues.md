# Issues Log — p134_check_if_last_char_is_a_letter

## Case
- Input C: `QCP_examples/CAV/verify_20260720_23354622919_p134_check_if_last_char_is_a_letter/verify_20260720_23354622919_p134_check_if_last_char_is_a_letter.c`
- Target function: `p134_check_if_last_char_is_a_letter`
- Deps spec: `SeparationLogic/examples/CAV/verify_20260720_23354622919_p134_check_if_last_char_is_a_letter/deps/p134_check_if_last_char_is_a_letter.v`

## Annotation
The C file came pre-annotated with:
- `Extern Coq` predicates: `problem_134_pre`, `problem_134_spec`, `is_alpha`, `ascii_range`
- `strlen` spec and `p134_check_if_last_char_is_a_letter` function spec with `With l len` / `Require` / `Ensure`
- The deps file defines `is_alpha`, `ascii_range`, `bool_of`, `ends_with_single_letter`, `problem_134_pre`, `problem_134_spec` as strict mathematical predicates (not algorithm mirrors).

No annotation changes were needed. The spec `problem_134_spec s output = bool_of output = true <-> ends_with_single_letter s` correctly captures the function's mathematical semantics.

## Symexec
Ran symexec successfully on the first try. Generated 10 return witnesses (`return_wit_1` through `return_wit_10`), one for each return path in the function.

## Manual Proof Obligations
10 manual VC proofs in `*_proof_manual.v`, all `Admitted` by symexec.

### Witness Analysis
The function has 10 return paths:
- **wit_1, wit_2**: return 0 — last char is alpha but second-to-last char is NOT space (retval≠1)
- **wit_3, wit_4**: return 1 — last char is alpha and second-to-last char IS space (retval≠1)
- **wit_5, wit_6**: return 1 — last char is alpha and n==1 (retval=1)
- **wit_7**: return 0 — last char > 122
- **wit_8**: return 0 — 90 < last char < 97
- **wit_9**: return 0 — last char < 65
- **wit_10**: return 0 — n==0 (empty string)

wit_1,2,3,4,5,6 are upper/lower case pairs; wit_1,2,3,4 involve `retval-2` (second-to-last char).

### Proof Strategy
For each witness, the key obligation is `problem_134_spec l <retval>`:
- **Return 0** (`retval=0`): `bool_of 0 = true` is `false`, so need `~ ends_with_single_letter l`
- **Return 1** (`retval=1`): `bool_of 1 = true` is `true`, so need `ends_with_single_letter l`

The main technical challenge: preconditions use `Znth (retval - k) (l ++ 0::nil) 0` (array with null terminator) while the spec `ends_with_single_letter` uses `Znth (Zlength l - k) l 0` (list without terminator). Since `retval = len = Zlength l`, the key conversion is via `app_Znth1` from AUXLib ListLib:
```
app_Znth1 : 0 <= i < Zlength l -> Znth i (l ++ l') d = Znth i l d
```

Each proof follows the pattern:
1. `pre_process` + `split_pure_spatial` + `cancel CharArray.full`
2. `split_pures` → first: `assumption` (forall k fact); second: `problem_134_spec`
3. Unfold specs, establish `retval = Zlength l` via `lia`
4. Assert `Hconv1` (and `Hconv2` for wit_1-4) converting `Znth (Zlength l - k) l 0 = Znth (retval - k) (l ++ 0::nil) 0` via `app_Znth1`
5. Split the iff; discharge each direction using `lia` and the converted bounds

### Issues Encountered
1. **`intro _` syntax error**: In the `sac` scope, `intro _` caused a parser error. Fixed by using `intro Hign` instead.
2. **`split` on nested conjunction**: `ends_with_single_letter l` unfolds to `A /\ (B \/ C) /\ (D \/ E)` = `A /\ ((B \/ C) /\ (D \/ E))`. A single `split` only splits the top-level `/\`, yielding 2 goals (not 3). Fixed by using `repeat split` which recursively splits all conjunctions.
3. **`subst retval` non-determinism**: `subst retval` could pick either `retval = 1` or `retval = len` depending on hypothesis order. Avoided by using `assert (Hrl : retval = Zlength l) by lia` and explicit `Hconv` assertions instead of substitution + rewrite.

## Final Check
- All 10 manual VCs proven with `Qed.` (no `Admitted`)
- No extra `Axiom` in `*_proof_manual.v` or deps
- `*_proof_manual.v` contains only witness theorem proofs (no helper definitions)
- Full compilation sequence passed: deps → goal → proof_auto → proof_manual → goal_check
- Temporary files (.tmp/, .aux) cleaned up

Final Result: Success
