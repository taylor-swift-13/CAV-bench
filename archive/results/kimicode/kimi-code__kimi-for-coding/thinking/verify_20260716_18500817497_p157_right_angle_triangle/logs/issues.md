# Issues — verify_20260716_18500817497_p157_right_angle_triangle

## Case summary

- Target function: `right_angle_triangle(int a, int b, int c)` in
  `QCP_examples/CAV/verify_20260716_18500817497_p157_right_angle_triangle/verify_20260716_18500817497_p157_right_angle_triangle.c`.
- Staged C already carried the complete annotation:
  `Require 0 < a,b,c <= 32767 && problem_157_pre_z(a,b,c) && emp`,
  `Ensure problem_157_spec_z(a@pre, b@pre, c@pre, __return) && emp`,
  with extern Coq predicates `problem_157_pre_z` / `problem_157_spec_z` from the
  read-only staged dep `deps/p157_right_angle_triangle.v`.
- The bound 32767 keeps `a*a + b*b <= 2147352578 < INT_MAX`, so the safety
  (overflow) side conditions are consistent with the contract; no annotation
  change was needed and the original C implementation was not touched.

## Issues encountered

1. **symexec**: ran once, completed to end of file on the first attempt
   (`Successfully finished symbolic execution`). No issue.
2. **generated proof_manual.v**: symexec left 4 manual obligations
   (`right_angle_triangle_return_wit_1..4`) as `Admitted`, plus 4 diagnostic
   `_split_goal_` stubs with `Proof. Abort.`.
   - Resolution: proved all 4 return witnesses with real proofs and removed the
     diagnostic `_split_goal_` stubs (per QCP rule the final manual must not
     contain `_split_goal_` or `Proof. Abort.`; they are diagnostics, not
     target witnesses). Witness statements and imports unchanged.
3. **proof shape**: each return witness is a disjunction of two identical
   entailments `TT && emp |-- "problem_157_spec_z ..." && emp`.
   - Proof pattern used (mirrors
     `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_proof_manual.v`):
     `left. pre_process. entailer!.` then `unfold problem_157_spec_z`,
     pick the correct disjunct of `right_triangle_z`, close with
     `reflexivity` / `tauto` / `exact PreH1`.
   - wit_1 (all three Pythagorean equalities false, return 0): right disjunct,
     `0 = 0 /\ ~ right_triangle_z`, negation proved by `tauto` from PreH1-PreH3.
   - wit_2 (`a*a + c*c = b*b`, return 1): left disjunct, second
     `right_triangle_z` disjunct.
   - wit_3 (`a*a + b*b = c*c`, return 1): left disjunct, first disjunct.
   - wit_4 (`b*b + c*c = a*a`, return 1): left disjunct, third disjunct.
   - All compiled with `Qed` on the first attempt; no residual issue.

## Examples referenced

- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_proof_manual.v`
  (return-witness proof pattern: `left. pre_process. entailer!.` + pure-prop
  reasoning).
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_goal.v`
  (witness/entailment shape reference).

## Final-check evidence

Full dependency-ordered QCP final-check sequence run from
`QualifiedCProgramming/` (opam switch `qcp-8.20`, Coq 8.20.1), all passed:

1. `coqc ... deps/p157_right_angle_triangle.v` — OK
2. `coqc ... p157_right_angle_triangle_goal.v` — OK
3. `coqc ... p157_right_angle_triangle_proof_auto.v` — OK (untouched generated
   output; safety witnesses remain QCP `Admitted` as designed)
4. `coqc ... p157_right_angle_triangle_proof_manual.v` — OK (4/4 manual
   obligations proved with `Qed`)
5. `coqc ... p157_right_angle_triangle_goal_check.v` — OK

Audit of `p157_right_angle_triangle_proof_manual.v`: no `Admitted.`, no
`Abort.`, no extra `Axiom`, no `_split_goal_`, no helper lemmas or other
top-level `Definition`/`Fixpoint`/`Inductive`/`Notation`; only the 4 witness
theorem proofs. Generated files (`goal`, `proof_auto`, `goal_check`) untouched
since symexec; `deps/` untouched; annotated C unchanged from staged version.
