# issues.md — verify_20260718_10460218883_p022_filter_integers

## Case
- Target function: `filter_integers` (filter a heterogeneous Python-value sequence,
  keeping integer elements in order; C encodes each value as a tag + integer payload).
- Active C: `QCP_examples/CAV/verify_20260718_10460218883_p022_filter_integers/verify_20260718_10460218883_p022_filter_integers.c`
- Active Coq dir: `SeparationLogic/examples/CAV/verify_20260718_10460218883_p022_filter_integers/`
- Contract (`Require`/`Ensure`) and original C implementation preserved unchanged.
  Deps spec `deps/p022_filter_integers.v` (defines `problem_22_pre_c`,
  `problem_22_spec_c`, `problem_22_prefix_c`, `filter_integer_payloads`) is read-only.

## Annotation work
The staged C carried only `Require`/`Ensure` and no loop invariant. Added one
`Inv Assert` before the filter loop (verification annotation only; no C/contract change):
- progress/bounds: `0 <= i <= values_size`, `0 <= output_size <= i`
- length facts: `Zlength(tags)==values_size`, `Zlength(values)==values_size`,
  `Zlength(output)==output_size`
- math state: `problem_22_prefix_c(tags, values, i, output)` (output = filter of first i)
- resources: `IntArray::full(types,..) * IntArray::full(int_values,..) *
  IntArray::seg(data,0,output_size,output) * IntArray::undef_seg(data,output_size,values_size) *
  data_at(&(out->data),data) * data_at(&(out->size),0)`, with `out<>0 && data<>0`.

Pattern modeled on `QCP_examples/QCP_demos_LLM/array_cases.c`
(`array_concat` / `array_vector_sum` progressive `seg`/`undef_seg` buffer build).

## symexec
`linux-binary/symexec ...` succeeded first try after adding the invariant. Generated
`_goal.v`, `_proof_auto.v`, `_proof_manual.v`, `_goal_check.v`.

## Manual proof (proof_manual.v) — real issues hit and resolved

1. **New `split_goal` / disjunction VC encoding (no precedent in demos).**
   Each `entail_wit_N` is `(spatial_entailment A) \/ (pure_residue B)`; `pre_process`
   auto-selects disjunct A and leaves the spatial entailment. The `*_split_goal_*`
   lemmas are pure residues (NOT in `VC_Correct`, but listed as `Abort`ed obligations).
   - For `split_goal_*` witnesses the constant `filter_integers_*_split_goal_*` does
     not auto-unfold under `intros`; fixed with `unfold <name>; intros` first.
   - `pre_process` on `return_wit_1` leaves `P |-- (left || right)`; Coq lowercase
     `right.` unfolds to `m, H : P m |- Q m`, which breaks `Exists`/`split_pure_spatial`/
     `cancel` (entailment-form tactics). Fixed by using the QCP tactic `Right.`
     (capital), which selects the right disjunct *staying in entailment form* (per
     `group-worker-proving/docs/separation-logic-whole-proof-tactics.md`).

2. **`Z_scope` shadows nat `<`.** With `Local Open Scope Z_scope`, `<` resolves to
   `Z.lt`, so nat goals like `n < length l` failed. Fixed with `%nat` suffixes and
   `Z2Nat.inj_lt` / `Nat2Z.id` / `Z2Nat.inj_succ` conversions in the `firstn_ext*`
   helpers.

3. **`simpl` over-unfolds `firstn`.** In `firstn_ext_nat_local`, `simpl` turned
   `firstn (S n') l'` into a stuck `match`, so `rewrite IHl` found no subterm.
   Fixed with explicit `change (... firstn (S (S n')) (a::l')) with (a :: firstn (S n') l')`
   (definitional) instead of `simpl`.

4. **`IntArray.seg_empty` is an entailment `seg x lo hi nil --||-- (hi=lo) && emp`.**
   Using it on the establishment goal introduces a `0 = 0` side-condition goal. Closed
   it together with the other pure facts via
   `split_pures; dump_pre_spatial; first [ exact PreH.. | lia | reflexivity ]`
   (`reflexivity` discharges `0=0`, `Zlength nil = 0`, and the computable
   `problem_22_prefix_c tags values 0 nil` by unfolding).

5. **Pure goals are entailments `<spatial> |-- <pure>`, not bare Props.** Each pure
   fact needed `dump_pre_spatial;` before `exact`/`lia`/`reflexivity`
   (same idiom as `array_cases_proof_manual.v`).

6. **Core filter-preservation math.** `problem_22_prefix_c` uses `firstn (Z.to_nat i)`,
   so preservation needs (a) `firstn (Z.to_nat (i+1)) l = firstn (Z.to_nat i) l ++
   [Znth i l 0]` and (b) `filter_integer_payloads (l1++[t]) (l2++[v]) =
   filter_integer_payloads l1 l2 ++ (if Z.eqb t 0 then [v] else [])` (equal lengths).
   Added genuinely-proved `_local` helper lemmas (matching the `array_cases`
   `_local` convention):
   - `firstn_ext_nat_local`, `firstn_ext_local`
   - `filter_integer_payloads_app_local`
   - `problem_22_prefix_step_int_local` (PY_INT branch), `problem_22_prefix_step_skip_local`
     (non-int branch), `problem_22_prefix_to_spec_local` (exit: `i = Zlength tags`
     ⇒ `firstn (length l) l = l` ⇒ `problem_22_spec_c`).

## Result
All 9 manual obligations in `proof_manual.v` discharged with real `Qed` proofs
(6 helpers + 3 split_goals + 4 main witnesses = 15 `Qed`), no `Admitted`/`Abort`/`Axiom`.
`proof_auto.v` left untouched (QCP-generated; its `Admitted` safety/partial-solve
witnesses are normal auto output per the task boundary, not manual obligations).

## final-check (dependency-ordered, sequential)
deps → goal → proof_auto → proof_manual → goal_check : all `coqc` exit 0.
`goal_check.v` compiles.
