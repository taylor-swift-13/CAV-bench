# Issues — verify_20260711_17505324781_p006_parse_nested_parens

Target function: `p006_parse_nested_parens` (scan a paren string, emit per-group max
nesting depth into a freshly malloc'd `IntArray{data,size}`).

Contract preserved verbatim; only verification annotation added: a single
`Inv Assert` loop invariant for the main `for` loop. No change to the executable
program or the function `Require`/`Ensure`.

## Spec / annotation design

The staged deps predicates are predicate-first "prefix state" observers over the
input list `l`:
- `paren_prefix_output/level/max/in_group(i, l)` = the four scanner accumulators
  after processing the first `i` characters (defined via the fixpoint
  `paren_scan_aux` on `sublist 0 i l`);
- `paren_step_output/in_group/level/max` = one-character transition;
- `problem_6_spec(l, out) := out = paren_output l`.

Loop invariant (before iteration `i`):
- scalars `level/max_level/in_group` equal `paren_prefix_level/max/in_group(i,l)`;
- output array split `IntArray::seg(data,0,out_size, paren_prefix_output(i,l)) *
  IntArray::undef_seg(data,out_size,len)` with `out_size = Zlength(paren_prefix_output(i,l))`;
- counting bound `out_size + in_group <= i`, `0 <= in_group <= 1`, `0 <= level <= i`;
- carried pure facts `Zlength l = len`, `forall k, 0<=k<len -> Znth k l 0 <> 0`,
  `CharArray::full(orig, len+1, app(l,[0]))`.

## Issue 1: `Assign Exec fail` at `data[out->size] = max_level` (symexec)

- Symptom: `fatal error: Assign Exec fail ...:114:16` when writing the int
  `undef_seg` element at index `out->size`.
- Cause: opening the `undef_seg` head element requires symexec to infer
  `out_size < len`. With only `out_size + in_group <= i` and `in_group <> 0`
  (branch), `in_group` was an unconstrained nonzero integer, so the bound could
  not be derived.
- Fix: added `0 <= in_group && in_group <= 1` to the invariant; then inside the
  write branch `in_group = 1`, giving `out_size < i < len`. Symexec succeeds.
  (Reference: `QCP_examples/QCP_demos_LLM/array_cases.c` `array_copy1` confirms int
  `undef_seg` boundary writes are supported when the index bound is provable.)

## Issue 2: return witnesses require facts not in the first invariant version

- `return_wit_1/2` demand `forall k,0<=k<len -> Znth k l 0 <> 0` and `Zlength l = len`.
  These were dropped because the initial invariant did not carry them.
- Fix: added both pure facts to the loop invariant; they are trivially preserved.

## Issue 3: `++` resolved to string concat inside proof_manual

- The generated proof_manual header opens `string_scope`, so `xs ++ ys` parsed as
  `String.append` and failed to type-check for lists.
- Fix: wrote all list operations with explicit `app`/`cons` (matching the goal
  file's own notation).

## Issue 4: no-arg `cancel` is not AC-complete

- After rewriting the prefix predicates, the residual spatial goal was the same
  multiset of atoms in a different order (the written `seg` is front-of-LHS but
  back-of-RHS). Plain `cancel` left the `seg`.
- Fix: `cancel (IntArray.seg ...)` explicitly first, then `cancel` for the rest.

## Proof structure (all discharged by real proofs, Qed, no Admitted/Axiom)

Helper lemmas (pure, by induction / list lemmas):
- `paren_scan_aux_snoc` — fold-over-append for the scanner fixpoint;
- `paren_prefix_state_step` (+ four projections) — scanning `i+1` chars = step of
  scanning `i` chars, via `sublist_split` + `sublist_single`;
- `paren_prefix_0`, `paren_prefix_full`, `Znth_l0`.

Witnesses:
- `entail_wit_1` — loop entry: `undef_full -> seg 0 0 nil * undef_seg` via
  `IntArray.undef_full_to_undef_seg` / `IntArray.seg_empty`.
- `entail_wit_2_1..2_6` — the six loop-body paths (space+ingroup / space+not /
  '(' with-new-max / '(' without / ')' level>0 / ')' level<=0): each proved by
  the step lemma specialized to the branch's character and `in_group`.
- `return_wit_1/2` — final `if (in_group)` closes the last group (or not);
  `paren_prefix_full` relates prefix state at `len` to the full `paren_output l`.

## Final-check result

symexec OK; dependency-ordered coqc all OK:
deps(string_bridge, p006) -> goal -> proof_auto -> proof_manual -> goal_check.
`goal_check.v` (`Module VC_Correctness : VC_Correct`) compiles => every VC discharged.

## Reference examples read

- `QCP_examples/CAV/.../p107_even_odd_palindrome*` (same `IntArray{data,size}` output shape);
- `QCP_examples/QCP_demos_LLM/array_cases.c` + `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  (undef_full/seg/undef_seg incremental-write pattern and cancel tactics);
- `listlib/General/Length.v`, `listlib/Base/Positional.v` (sublist/Znth/Zlength lemmas);
- `SeparationLogic/ArrayLibCore.v` (`undef_full_to_undef_seg`, `seg_empty`).
