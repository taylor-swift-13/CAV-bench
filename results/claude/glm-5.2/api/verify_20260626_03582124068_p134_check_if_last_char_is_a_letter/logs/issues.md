# Issues Log

## Case: p134_check_if_last_char_is_a_letter

### Summary
Direct-proof case (no refinement/safeExec). The C function checks if the last character
of a string is an alphabetical character and is not part of a word (separated by space).

### Annotation
The contract and annotation were already staged by the runner. No annotation changes were needed.
The spec uses `problem_134_spec`, `ends_with_single_letter`, `is_alpha`, `bool_of`, and `ascii_range`
definitions from the deps `.v` file. These are strict mathematical property definitions (not algorithm mirrors).

### Symexec
Symexec ran successfully on the first attempt, generating 27 safety witnesses, 10 return witnesses,
and 4 partial-solve witnesses. The safety and partial-solve witnesses are in `proof_auto.v` (Admitted,
auto-proven obligations). The 10 return witnesses in `proof_manual.v` required manual proof.

### Manual Proof (10 return_wit obligations)

All 10 return witnesses are separation-logic entailments where:
- LHS: pure facts about character ranges + `CharArray::full(txt, len+1, app l [0])`
- RHS: `forall k, no-zero-chars` + `problem_134_spec l retval` + `CharArray::full(...)`

The spatial part (`CharArray.full`) cancels on both sides. The pure part requires proving
`problem_134_spec l 0` (return 0) or `problem_134_spec l 1` (return 1).

**Key lemma used:** `app_Znth1` from `ListLib.General.Length` — relates
`Znth i (l ++ [0]) d` to `Znth i l d` when `0 <= i < Zlength l`.

This bridges the C-level `Znth (retval - 1) (app l [0]) 0` (from reading `txt[n-1]`)
with the spec-level `Znth (Zlength l - 1) l 0` (used in `ends_with_single_letter`).

**Proof patterns:**

1. **return_wit 1, 2** (ret=0, alpha last char, len≠1, second-to-last ≠ 32):
   NOT ends_with_single_letter — third conjunct fails (len≠1 and second-to-last≠32).

2. **return_wit 3, 4** (ret=1, alpha last char, len≠1, second-to-last = 32):
   ends_with_single_letter — all conjuncts hold (right disjunct of third).

3. **return_wit 5, 6** (ret=1, retval=1, alpha last char):
   ends_with_single_letter — len=1 (left disjunct of third).

4. **return_wit 7** (ret=0, last char > 122):
   NOT ends_with_single_letter — is_alpha fails (char beyond ASCII letter range).

5. **return_wit 8** (ret=0, last char 91-96):
   NOT ends_with_single_letter — is_alpha fails (between uppercase and lowercase ranges).

6. **return_wit 9** (ret=0, last char < 65):
   NOT ends_with_single_letter — is_alpha fails (below letter range).

7. **return_wit 10** (ret=0, retval=0, len=0):
   NOT ends_with_single_letter — first conjunct fails (1 ≤ 0 is false).

### Issues Encountered
- Initial attempt used `intro _` which caused a syntax error; fixed by using `intro Hjunk`.
- Bullet nesting depth required switching to `{ }` braces for nested sub-proofs.

### Final Status
All 10 manual proof obligations discharged with real proofs. No Admitted or Axiom in proof_manual.v.
Full final-check sequence passes: symexec → deps → goal → proof_auto → proof_manual → goal_check.

Reference examples consulted:
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v` — tactic patterns (pre_process, split_pure_spatial, cancel, dump_pre_spatial, lia)
- `SeparationLogic/listlib/General/Length.v` — `app_Znth1` lemma
