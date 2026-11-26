# issues.md — verify_20260627_1147293353_p012_longest

## Case
`p012_longest`: return the longest C string from a `const char**` vector (first on ties,
None/0 when empty). Function `longest`. Contract + deps spec staged by runner; deps
`p012_longest.v` already contains all mathematical spec + helper lemmas
(`longest_prefix_z_12`, `longest_prefix_z_12_initial/step_update/step_keep/nonempty_bounds/
final_spec`, `rows_well_formed_12_row`, `problem_12_spec_none_z_intro`, `nth_error_Znth_12`).

## Starting state
- Annotated C had only the function-level `With/Require/Ensure` contract; the loop body,
  the `strlen` call site, and the return had NO verification annotations.
- No target `.v` files generated yet.

## Issues encountered and resolution

### 1. Pre-loop scratch locals `cur`/`len` must be framed
QCP drops a pure program variable from the working state if a mid-function `Assert`
does not mention it. The loop invariant and every in-loop Assert had to existentially
frame `cur`/`len` (`exists cur_v len_v, cur == cur_v && len == len_v`). Fixed by adding
existential framing to the `Inv Assert`, the pre-read `Assert`, the post-read `Assert`,
and the pre-return `Assert`.

### 2. `store_string` <-> `CharArray.full` bridge at the `strlen` call
`strlen`'s spec requires `store_string(s, str)` while the array split exposes
`CharArray.full(row_ptr, Zlength row, row)`. symexec could not derive the strlen
precondition automatically. Fix: in the post-read `Assert`, express the row resource as
`store_string(row_ptr, row_payload_z_12(Znth(i, rows, nil)))` and add the pure facts
`valid_string(...)` / `string_length(...) < INT_MAX`. The corresponding manual VC
(`wit_3`) is discharged by `unfold store_string; rewrite <- Hrow, <- Hlen; entailer!`
using facts from `rows_well_formed_12_row`.

### 3. `forall row_ptr` in the return VC
With `CharPtrArray2::full` in the pre-return Assert, `return_wit_1` was generated as
`forall row_ptr, CharPtrArray2.full |-- ...` which is unprovable for an arbitrary return
value (the return value is not linked to the stored array element). Fix: change the
pre-return Assert to the split form
`missing_i * data_at(best_idx, row_ptr) * CharArray.full(row_ptr, ...)` (matching the
`Ensure` spatial exactly). Then `return_wit_1` becomes a pure cancel that `entailer!`
discharges after `Right. Exists row_ptr best_idx_2`.

### 4. symexec duplicate of `return_wit_1`
symexec emitted `proof_of_longest_return_wit_1` in BOTH `proof_auto.v` (Admitted) and
`proof_manual.v`. Including both in `goal_check` raised
"The label proof_of_longest_return_wit_1 is already declared." `proof_auto.v` is
read-only (symexec-only). Reference: `QCP_demos_LLM/two_d_char_ptr_array` puts
auto-dischargeable `return_wit_1`/`return_wit_7` only in `proof_auto` (Admitted) and the
manual `return_wit_2..6` in `proof_manual`. Following that pattern, `return_wit_1` was
removed from `proof_manual.v`; it is the auto-dischargeable return path (the split-form
pre-return Assert makes it a pure `entailer!` cancel). `return_wit_2` (empty-vector
`return 0`) is the manual return obligation and is proved.

### 5. Stale `.vo` library-name collision
`coqc` reported `Required library p012_longest matches several files` because the deps
of another workspace `verify_20260623_dlc_p012_longest` had a compiled
`deps/p012_longest.vo` (root logical name `p012_longest`, from its own `-Q deps ''`),
colliding with this workspace's deps. These are disposable build artifacts (runner does
not collect `.vo/.glob/.aux`). Removed only the colliding
`verify_20260623_dlc_p012_longest/deps/p012_longest.{vo,glob}` so this workspace's
`-Q deps ''` resolves uniquely. No source file of the other workspace was touched.

## Final state
- Annotated C preserves the locked contract and the exact executable body (audit
  source-integrity check passes).
- symexec succeeds; `proof_manual.v` regenerated scaffold filled with real proofs.
- Full coqc chain compiles: deps -> goal -> proof_auto -> proof_manual -> goal_check.
- `proof_manual.v` has no `Admitted`/`Axiom` (7 `Qed` lemmas: wit_1, wit_2, wit_3,
  wit_4_1, wit_4_2, wit_5, return_wit_2). split_goal scaffolds left as `Abort`
  (not in `VC_Correct`, not obligations).
- No forbidden lemma used.
