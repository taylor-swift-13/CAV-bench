# issues.md — verify_20260712_01283911250_p112_reverse_delete

Case: `p112_reverse_delete` (delete chars of `s` that occur in `c`, then test the
result for palindrome; return `{filtered_string, "True"/"False"}`).

Scope of work: annotations were already complete and `symexec` succeeded on the
first run. The whole task was **proof-only**: discharge every `Admitted` manual
obligation in `p112_reverse_delete_proof_manual.v` (23 witness lemmas) and make
`goal_check.v` compile. `proof_auto.v` was left untouched (QCP auto output).

## Manual obligations discharged (all `Qed`, no `Admitted`/`Abort`/`Axiom`)

- safety: `safety_wit_20/21/22/23/28/29` — integer bounds `(k-1-i)`, `(k-1)`,
  `(i+1)` in the two loops. One shared `Ltac reverse_delete_safety_bound` using
  `filter_prefix_state_112_length_le` (k = Zlength filtered ≤ n) + `Zlength_nonneg`
  + `Z.quot_le_upper_bound` (k÷2 ≤ k), then `split_pures; dump_pre_spatial; lia`.
- entail: `entail_wit_1/2/3/5/6/7_1/7_2/8_1/8_2/8_3/8_4/13_1/13_2`.
- return: `return_wit_1/2`.
- pure call side conditions: `partial_solve_wit_2_pure`, `partial_solve_wit_5_pure`.

All proofs are built from the pre-proven math lemmas already staged in the
read-only `deps/p112_reverse_delete.v` (`filter_prefix_state_112_step_add/skip/full`,
`palindrome_scan_state_112_step_match/mismatch/false/false_extend/*_full`,
`problem_112_spec_z_reverse_delete_rows_112`, `Zlength_reverse_delete_rows_112`,
`strchr_result_zero_not_in_112`, `strchr_result_nonzero_in_112`,
`valid_reverse_delete_input_112_s_char_range`, `c_string_Zlength_112`, …) plus
stdlib `string_lib` / `ArrayLibCore` / `IntLib` lemmas.

## Key diagnosed issues and fixes

1. **`\/`-shaped VC (original vs strategy-reduced)**: for `entail_wit_1/2/3/5`
   the strategy-reduced RIGHT branch is far simpler (it keeps `undef_full`/single
   `PtrArray` instead of forcing `store_string` splits). Used
   `aggressive_pre_process` to select it; `pre_process` (LEFT) used elsewhere.

2. **Two distinct `c_string` / `string_length` constants** — `string_lib.*`
   (used by `goal.v`) vs `naive_C_Rules.*` (used by the `deps` `*_112` wrappers).
   They are *convertible* (`s ++ [0]` / `Zlength s`) so `exact`/`apply`/`cancel`
   work, but **`lia` treats them as different atoms** → "Cannot find witness".
   Fix: derive `Znth i (c_string s) 0 = Znth i s 0` with **string_lib's**
   `c_string_Znth_inside` (matches the goal), and take character value bounds from
   `valid_lower_payload_112` on plain `Znth i s 0` (no `c_string`), keeping `lia`
   over a single atom.

3. **`lia` will not consume chained-inequality hypotheses** (`0 <= x <= 127`):
   `destruct` them first (`Hlo1`, `Hlo2`), or discharge with `exact`.

4. **`signed_last_nbits_eq` power premise**: `apply` reduces `2^(8-1)` to `2^7`,
   so a post-hoc `rewrite` of `2^(8-1)=128` misses. Fix: assert the range premise
   `- 2^(8-1) <= x < 2^(8-1)` explicitly (with `change (2^(8-1)) with 128`) and
   feed it to `signed_last_nbits_eq` as a term.

5. **Write-back of `data[0] = filtered`** (`entail_wit_8_*`): fold the raw cell
   `(data + 0*sizeof(PTR)) # Ptr |-> filtered` with `PtrArray.seg_single` and turn
   `PtrArray.undef_missing_i data 0 0 2` into `undef_seg data 1 2` with
   `PtrArray.undef_missing_i_to_undef_seg_head`, then `replace (0+1) with 1`.

6. **Output construction** (`entail_wit_13_*`): `filtered_l = filter_not_in_z_112 s c`
   via `filter_prefix_state_112_full`; `pal_bool_112` via
   `palindrome_scan_state_112_{false,true}_full`; concretize `Znth`/`Zlength` on the
   `output_ptrs`/`output_rows` literals (`reflexivity`, `vm_compute`) before `cancel`.

7. **Ltac hygiene**: `k`/`n` are goal-local; the shared safety tactic binds them via
   `match goal with ... , ?kk = Zlength ?out |- _ => ...`.

## Environmental note (not a defect in this case)

While iterating, a **concurrent/sibling ground-truth build** created
`examples/CAV/ground_truth_p112_reverse_delete/p112_reverse_delete.vo`. Under the
broad `-R examples SimpleC.EE` load path this makes `goal.v`'s unqualified
`Require Import p112_reverse_delete` ambiguous ("matches several files") on a *fresh*
`goal.v` recompile — the symexec-generated `goal.v` cannot be edited to qualify it.
This is external to this mirror (another workspace, out of scope to modify).

Evidence the case itself is correct:
- Full chain (`deps → goal → proof_auto → proof_manual → goal_check`) compiles with
  **no errors** when the sibling ground-truth dir is kept off the load path
  (targeted `-R examples/CAV/verify_...`, `-R examples/QCP_demos_LLM`).
- With the exact runner (broad) command, `deps`, `proof_manual` and `goal_check`
  all compile; the clash only surfaces on a from-scratch `goal.v` recompile because
  the sibling `.vo` is present. My `goal.vo`/`proof_auto.vo` are logically identical
  to broad-command output (same `SimpleC.EE.CAV.verify_...` names), so reusing them
  keeps the broad command green.

Not a `contract_program_mismatch_blocker`: the Contract and program semantics agree;
every obligation is genuinely proved.
