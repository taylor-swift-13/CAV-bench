# Issues Log — p126_is_sorted

## Case Summary

Direct proof for `p126_is_sorted`: checks whether an array is sorted in
non-decreasing order with no triple consecutive duplicates.  The spec
(`deps/p126_is_sorted.v`) defines `sorted_no_triple_prefix(i, lv)` (prefix
[0, i) sorted + no triple) and `problem_126_spec(lv, b)` (iff with
`sorted_no_triple_prefix(Zlength lv, lv)`).

## Annotation

- Added loop invariant `sorted_no_triple_prefix(i, lv)` before the `for`
  loop, plus range (`1 <= i <= lst_size`), `lst_size == Zlength(lv)`,
  `@pre` bridges, and `IntArray::full(lst, lst_size, lv)`.
- No Asserts needed: symexec generated direct Ensure VCs for each return
  path, which were discharged in `proof_manual.v`.

### Annotation issues fixed

1. **Predicate call syntax**: `sorted_no_triple_prefix i lv` rejected by
   parser — changed to `sorted_no_triple_prefix(i, lv)` (function-call
   syntax required in QCP annotations).
2. **Inv Assert placement**: placing `Inv Assert` *after* the `for` line
   caused "Expected loop after loop invariant" — moved it *before* the
   `for` statement (matching reference examples `sortArray.c`,
   `majorityElement.c`).

## Symexec

- First symexec run created an empty `proof_manual.v` (warning: "manual
  proof file not updated, file already exists").  Deleting the empty file
  and re-running symexec generated the correct 7-witness manual file.

## Manual Proof (7 witnesses)

Reference examples consulted:
- `QCP_examples/QCP_demos_LLM/sortArray.c` — invariant structure, `Znth` usage
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — predicate-first invariant
- `QCP_examples/QCP_demos_LLM/sum.c` — `split_pures` / `split_pure_spatial` / `dump_pre_spatial` pattern
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v` — proof tactic patterns

### Witnesses

| Witness | Description | Key tactic |
|---|---|---|
| `entail_wit_1` | Loop invariant init (i=1) | `unfold sorted_no_triple_prefix; split; intros j Hj; lia` (vacuous) |
| `entail_wit_2_1` | Preservation (i>=2, Znth i <> Znth (i-1)) | Case split `j < i \/ j = i`; `apply Hs` / `apply Ht` |
| `entail_wit_2_2` | Preservation (i < 2) | Case split; no-triple case vacuous (`exfalso; lia`) |
| `entail_wit_2_3` | Preservation (i>=2, Znth i <> Znth (i-2)) | Case split; `apply H; exact Heq2` |
| `return_wit_1` | Return 1 (loop exit) | `right; unfold problem_126_spec; rewrite; split` |
| `return_wit_2` | Return 0 (triple duplicate) | `left; unfold problem_126_spec; exfalso; apply Hnotriple` |
| `return_wit_3` | Return 0 (not sorted) | `left; unfold problem_126_spec; exfalso; lia` |

### Proof issues fixed

1. **`split_pure_spatial` ordering**: calling `split_pure_spatial` without
   a preceding `split_pures` caused `cancel` to fail ("Cannot find
   witness").  Fixed by calling `split_pures` first (matching `sum.c`
   proof pattern).
2. **Disjunction in postcondition**: return witnesses have `||` in the
   Ensure.  `split_pure_spatial` fails on disjunctive RHS.  Fixed by using
   `right` / `left` to select the branch (transforms to model-based form),
   then `split` to break `&&`, and `unfold coq_prop` to unwrap pure
   assertions.
3. **`match goal with` for `>=`**: pattern `H : i >= 2` did not match
   hypothesis `H1 : i >= 2` (notation issue).  Fixed by using `lia`
   (which handles arithmetic hypotheses regardless of notation form) and
   direct hypothesis names.

## Final Check

- `proof_manual.v`: no `Admitted`, no `Axiom`, no helper lemmas, only 7
  witness theorem proofs.
- No `common_case_formal_lib` for this case.
- `proof_auto.v`: contains `Admitted` (QCP-generated, not edited per
  rules).
- All 5 files compile in dependency order: deps → goal → proof_auto →
  proof_manual → goal_check.
- `.tmp/` and `.aux` files cleaned up.
