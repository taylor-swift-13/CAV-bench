# Issues — verify_20260711_2320254394_p017_parse_music

Case: `p017_parse_music` (HumanEval #17 music-note parser). Direct proof.
Contract (`Require`/`Ensure`) and executable program preserved; only the loop
`Inv Assert` was added as verification annotation.

## Spec understanding (deps, read-only)

`deps/p017_parse_music.v` gives the scan spec:
- `note_state_step state ch` — one DFA step over states {0,1,2,3,4,5}.
- `music_step_output out state ch` / `music_final_output out state` — emit a beat
  count (4/2/1) on a space when the pending note is complete.
- `music_scan_aux` folds these over the char list; `music_prefix_output i l`
  and `music_prefix_state i l` are the output/state after scanning `i` chars;
  `music_output l` = final flush; `problem_17_spec l out := out = music_output l`.

The loop is a direct realization of `music_scan_aux`; the natural invariant
records that after `i` chars the built array holds `music_prefix_output i l`
and `state = music_prefix_state i l`.

## Issue 1 — no loop invariant in staged C

The staged C had the full function contract and predicate imports but no
`Inv Assert` for the `for` loop, so symexec had nothing to check the loop
against. Added an `Inv Assert` (predicate-first): `cur_size == Zlength(music_prefix_output(i,l))`,
`state == music_prefix_state(i,l)`, `0 <= cur_size <= i`, plus the
`IntArray::seg(data,0,cur_size,music_prefix_output(i,l)) * IntArray::undef_seg(data,cur_size,len+1)`
"written prefix + undef suffix" shape and the char buffer / struct fields.
Reference shapes: `QCP_examples/QCP_demos_LLM/array_cases.c` (array_copy1 / memset
seg+undef_seg), `QCP_examples/QCP_demos_LLM/test_write.c` (incremental append).

## Issue 2 — return witnesses required `out != 0`

The `Ensure` needs `__return != 0`, so every `return_wit_*` had `out <> 0` in the
RHS, but it was not among the loop-body/return hypotheses (lost across the loop).
Fix: added `out != 0` to the loop `Inv Assert`. It is available at loop entry
from the `malloc_int_array_struct` post (`retval <> 0`) and is trivially
preserved. Re-ran symexec; witness structure unchanged apart from carrying
`out <> 0`.

## Issue 3 — manual VC math (proof_manual.v helper lemmas)

Core lemmas proved (genuine mathematical properties, not algorithm mirrors):
- `music_scan_aux_app` — scan distributes over `++` (induction).
- `music_prefix_output_0` / `music_prefix_state_0` — empty-prefix base case.
- `music_prefix_step` — one-step unfolding of `music_prefix_output/state` at
  index `i` via `sublist_split` + `sublist_single` + `music_scan_aux_app`.
- `music_output_eq` — `music_output l` = final flush of the full-length prefix
  (via `sublist_self`).
- Per-branch results (`branch_space_*`, `branch_ns_*`) computing the DFA step
  and the emitted beat for each of the 12 loop branches, plus `mfo_*` /
  `nss_*` reductions of `music_final_output` / `note_state_step` on the
  concrete states/chars. All discharged by `reflexivity` / targeted
  `Z.eqb_neq` rewrites; no `Admitted`, `admit`, `Axiom`, or `Abort`.

The 17 witnesses (entail_wit_1, 2_1..2_12, return_wit_1..4) each: `pre_process`,
bridge `Znth i (l++[0]) 0 = Znth i l 0` (`app_Znth1`), select the branch lemma,
`Exists` the new size, rewrite output/state, close with `entailer!`. Reference
proof style: `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
(memset/array_copy1 seg reasoning), tactics from
`.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`.

## Minor Coq-plumbing fixes

- `++`/`::` resolved to `string_scope` under the generated header; replaced with
  explicit `app`/`cons` (scope-independent, matching goal.v style).
- bare `subst` eliminated `len`; used targeted `subst retval_3 music_string_pre`.
- asserted hypothesis names collided with `pre_process` names (`H1`…); renamed to
  `Hne*`.
- `entailer!` leaves return side-goals in an order-dependent way; used an
  order-independent `first [ … | rewrite Zlength_app_cons; lia | lia | assumption ]`.

## Note on proof_auto.v

`proof_auto.v` contains `Admitted.` placeholders — this is the normal
QCP-generated form (reference cases array_cases/sum/sll/chars proof_auto all do
the same). It was not edited. The manual burden lives in `proof_manual.v`, which
is fully discharged, and `goal_check.v` (the `VC_Correct` module check)
compiles.

## Final check

`symexec` succeeded; dependency-ordered `coqc` of
`deps/string_bridge → deps/p017_parse_music → goal → proof_auto → proof_manual → goal_check`
all return rc=0. No `Admitted`/`admit`/`Axiom`/`Abort` in `proof_manual.v`.
