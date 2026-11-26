# Issues — verify_20260718_1306405993_p053_add (p053_add)

## Case summary

Target function `p053_add` is `int add(int x, int y) { return x+y; }`.
Contract (unchanged): `Require INT_MIN<=x<=INT_MAX && INT_MIN<=y<=INT_MAX && INT_MIN<=x+y<=INT_MAX && emp`,
`Ensure problem_53_spec(x@pre, y@pre, __return) && emp`, where
`problem_53_spec x y output := output = x + y` (deps/p053_add.v).

## Phase results

- symexec (canonical command from runner prompt, run from QualifiedCProgramming root):
  succeeded on first run, generated `p053_add_goal.v`, `p053_add_proof_auto.v`,
  `p053_add_proof_manual.v`, `p053_add_goal_check.v`.
- Generated VC layout:
  - `add_safety_wit_1` (bounds entailment) lives in `proof_auto.v` as QCP-generated
    `Admitted` skeleton — left untouched per verify-skill rule (proof_auto.v is normal
    QCP output; only proof_manual.v is the manual burden).
  - `add_return_wit_1` (return VC) is the single manual obligation in `proof_manual.v`,
    originally `Proof. Admitted.`
  - `add_return_wit_1_split_goal_1` is a QCP diagnostic lemma ending in `Proof. Abort.`
    (not a VC_Correct obligation per separation-logic-whole-proof-tactics.md); left as-is.

## Manual obligation diagnosis and fix

- `add_return_wit_1` is a disjunction of two identical branches (original VC / strategy
  VC), each: `forall x_pre y_pre (PreH1..PreH6), TT && emp |-- problem_53_spec x_pre y_pre (x_pre+y_pre) && emp`.
- The entailment is trivially valid: `problem_53_spec x_pre y_pre (x_pre+y_pre)` unfolds
  to `(x_pre+y_pre) = x_pre+y_pre` (reflexivity, from the C `return x+y` and the spec
  definition), and the spatial side is `emp |-- emp`.
- `pre_process.` is the canonical QCP opener (selects the original branch, intros vars
  and bound hypotheses PreH1..PreH6, runs entailment automation) and closes the goal.
- Replaced `Proof. Admitted.` with:
  ```coq
  Proof.
    pre_process.
  Qed.
  ```
- Genuineness check: `Print Assumptions proof_of_add_return_wit_1` (via a `.tmp/` probe)
  returned `Closed under the global context` — the manual obligation is discharged with
  NO axioms, NO Admitted, independent of the admitted safety witness in proof_auto.v.

## Final-check

Dependency-ordered coqc (exact runner commands), all EXIT 0:
deps/p053_add.v → p053_add_goal.v → p053_add_proof_auto.v → p053_add_proof_manual.v → p053_add_goal_check.v.

`proof_manual.v` contains no `Admitted.` and no extra `Axiom`; the only non-`Qed`
construct is the QCP split_goal diagnostic `Proof. Abort.` (allowed by convention, not a
VC_Correct obligation).

## No blocker

No `contract_program_mismatch_blocker`: the contract (`__return = x + y`) matches the
program (`return x+y`) exactly, and the overflow precondition `INT_MIN <= x+y <= INT_MAX`
is given by `Require`. Annotation/proof fully discharge the case.

## Reference examples read (current-failure-driven)

- SeparationLogic/examples/QCP_demos_LLM/array_auto_proof_auto.v — confirmed `Admitted`
  skeleton in proof_auto.v is normal QCP output.
- SeparationLogic/examples/QCP_demos_LLM/array_auto_proof_manual.v — empty manual file
  pattern (auto-only case).
- SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v — return_wit
  `pre_process; split_pure_spatial` pattern.
- SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v — `split_pure_spatial` +
  `dump_pre_spatial` pure-goal pattern.
- SeparationLogic/examples/QCP_demos_LLM/eval_proof_manual.v — minimal `pre_process. Qed.`
  / `pre_process; lia` patterns.

Final Result: Success
