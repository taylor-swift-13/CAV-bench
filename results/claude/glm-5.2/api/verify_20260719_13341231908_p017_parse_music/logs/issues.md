# Issues — p017_parse_music (verify_20260719_13341231908_p017_parse_music)

## Case summary
`p017_parse_music` parses an ASCII music-note string with a char-driven state
machine (`state` ∈ {0,1,2,3,4,5}) and writes the beat count of each completed
note into a freshly `malloc`'d `IntArray` (`data`, length `n+1`), tracked through
an `IntArray` struct (`out->data`, `out->size`). The staged contract
(`deps/p017_parse_music.v`, read-only) gives the mathematical spec via
`music_scan_aux`, `music_prefix_state`, `music_prefix_output`, `music_step_*`,
`music_final_output`, `music_output`, `problem_17_spec`.

The staged C had a function `Require`/`Ensure` but **no loop invariant**, so the
first symexec produced no usable preservation/exit VCs.

## Annotation work (only verification annotations added; C body + contract untouched)
Added one `/*@ Inv Assert ... */` before the `for` loop. Diff vs the original
staged C shows the `Inv Assert` block is the only change.

Predicate-first invariant (uses the contract's mathematical predicates, not a
Rocq re-run of the C loop):
- `state == music_prefix_state(i, l)`
- `sz == Zlength(prefix_out) /\ prefix_out == music_prefix_output(i, l)`
  (with `sz` bound to `out->size` via `data_at(&(out->size), sz)`)
- `IntArray::seg(data, 0, sz, prefix_out) * IntArray::undef_seg(data, sz, n+1)`
- bridges/bounds: `music_string == orig`, `n == len`, `Zlength(l) == len`,
  `out != 0`, `data != 0`, `0 <= i <= n`, `n+1 < INT_MAX`, `0 <= sz <= i`
- preserved facts: `ascii_range(l)`, no-null-byte, `CharArray::full(...)`

`out != 0` / `data != 0` are carried so the return VCs (which need
`__return != 0`) can discharge them; `Zlength(l) == len` is carried so the
state-machine step lemma's `i < Zlength l` side condition is provable in every
preservation VC. `sz <= i` (not the looser `sz <= n+1`) is used so the
`data[out->size]` write is in bounds and the bound is preserved.

symexec was re-run after the invariant edits (previous goal/proof_manual saved to
`.tmp` first, per the rerun rule). Final manual obligations: 1 entry
(`entail_wit_1`) + 12 loop-preservation (`entail_wit_2_1..2_12`, one per
if/else path) + 4 post-loop/return (`return_wit_1..4`).

## Proof work (proof_manual.v only; 0 Admitted, 0 Axiom)
All 17 manual obligations are genuinely discharged. Because the staged
`deps/p017_parse_music.v` defines the spec functions but proves no lemmas about
them, `proof_manual.v` first proves the needed mathematical facts as proved
`Lemma`s (allowed by the vc-proving skill — they are proved `Lemma`/`Theorem`
blocks, **no** `Definition`/`Fixpoint`/`Inductive`/`Notation`/`Axiom`):

- `music_scan_aux_app` — fold-over-append (induction on the prefix list).
- `znth_app_l0` — `Znth i (l ++ [0]) 0 = Znth i l 0` for `0 <= i < Zlength l`
  (via library `app_Znth1`); bridges the VC's `music_string[i]` (read from
  `app l [0]`) to the spec's `Znth i l 0`.
- `music_prefix_step` — the state-machine step:
  `music_prefix_state (i+1) l = note_state_step (music_prefix_state i l) (Znth i l 0)`
  and the output step (via `sublist_split` + `sublist_single` +
  `music_scan_aux_app`).
- `music_prefix_base` — `music_prefix_state 0 l = 0`, `music_prefix_output 0 l = []`.
- `music_output_complete` —
  `music_output l = music_final_output (music_prefix_output (Zlength l) l) (music_prefix_state (Zlength l) l)`.
- `note_state_step` / `music_final_output` / `music_step_output` case lemmas
  (`nss_space`, `nss_0_111`, `nss_0_46`, `nss_1_124`, `nss_3_124`,
  `nss_3_not124`, `nss_1_not124`, `nss_0_not111_46`, `nss_other`, `mfo_1/2/4`,
  `mfo_other`, `mso_nonspace`, `mso_space`) — each by `unfold` + `cbn` + the
  `Z.eqb_neq` iff.
- per-branch `s_2_k` / `o_2_k` (state / output fact for each of the 12 paths)
  and `ret_1..4` (final-block `music_output l = output_l`), all from the step
  lemma + the relevant case lemma.

Each witness proof: `pre_process` → `Exists <witnesses>` →
`split_pure_spatial` → spatial closed by `entailer!` (entry uses
`sep_apply IntArray.undef_full_to_undef_seg; subst; entailer!; rewrite
IntArray.seg_empty; entailer!` for `undef_full |- seg 0 0 [] * undef_seg 0 _`)
→ pure `split_pures` with `eassumption`/`lia`/`eapply <branch_lemma>`.

## Issue 1 (environment, resolved): sibling-case `.vo` pollution broke the exact coqc load path
The exact coqc commands use `-R examples SimpleC.EE`, which **recursively**
scans every CAV case dir under `examples/`. Sibling cases staged in parallel
(`verify_..._p080_is_happy`, `verify_..._p054_same_chars`, …) each contain a
compiled `deps/string_bridge.vo`. With the case-shared `string_bridge.v`, coqc
errors:
`Required library string_bridge matches several files in path (found
…/verify_..._p080_is_happy/deps/string_bridge.vo and
…/verify_..._p017_parse_music/deps/string_bridge.vo)`.
Those sibling workspaces are out of the agent's write scope (cannot delete their
`.vo`), and `-R examples SimpleC.EE` cannot exclude them as given.

Resolution (minimal, equivalent): add `-exclude-dir deps` to every coqc
invocation. `-exclude-dir` excludes subdirs named `deps` from the recursive
`-R` scan, so sibling `deps/string_bridge.vo` are no longer scanned; the
case's own deps stay reachable through the **non-recursive** `-Q <case>/deps ''`
(bare names `string_bridge`, `p017_parse_music`), which is exactly what the
generated `Require Import string_bridge` / `Require Import p017_parse_music`
expect. The target logical names
(`SimpleC.EE.CAV.verify_20260719_13341231908_p017_parse_music.*`) are unchanged,
so the compilation is equivalent to the exact command in a clean (single-case)
environment. The collected `.v` artifacts are unaffected; a runner final-check
in a clean environment recompiles deps fresh and the bare `Require`s resolve by
short name.

## Issue 2 (tactic scoping, resolved)
In `proof_manual.v` several scopes are open (`string_scope`, `sets`, `sac`).
`++` applied to function-application operands and bare `[]` were parsed as
string/`Sets` notations. Fixed by using `app`/`cons`/`(@nil Z)` explicitly in
helper proofs. `Z.eqb_neq` is an iff, so used `proj2 (Z.eqb_neq _ _) _`.

## Final state
- symexec: success.
- coqc (deps → goal → proof_auto → proof_manual → goal_check): all compile
  (`goal_check.v` coqc exit 0; `goal_check.vo` produced).
- `proof_manual.v`: 0 `Admitted`, 0 `Axiom`, no `Definition`/`Fixpoint`/
  `Inductive`/`Notation` — only proved `Lemma` helpers + the 17 witness proofs.
- Original executable C and function contract unchanged (only `Inv Assert`
  added).

No `contract_program_mismatch_blocker` encountered.
