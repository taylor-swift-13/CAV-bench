## Issue 1: Generated manual proofs were all placeholders

- Symptom: `p071_triangle_area_proof_manual.v` generated with `Abort.` diagnostics lemmas and `Admitted.` for all manual witnesses.
- Location: `SeparationLogic/examples/CAV/verify_20260715_23060223835_p071_triangle_area/p071_triangle_area_proof_manual.v`
- Resolution: Replaced every placeholder proof with real proofs.
  - Safety witnesses were discharged from `problem_71_pre_z` integer-bound conjuncts.
  - Return witnesses were discharged by unfolding `problem_71_spec_z`, `valid_triangle_71_z`, and `heron_radicand_71_z`.

## Issue 2: Entailment proof scripts needed direct `entailer!` handling

- Symptom: Initial proof scripts failed with `Cannot find witness`, `No such goal`, and incomplete-proof errors when treating entailment lemmas as plain pure goals.
- Resolution: Reworked the scripts so separation-logic goals first use `entailer!`, then finish the remaining arithmetic obligations from the relevant conjuncts of `problem_71_pre_z`.

## Validation

- `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260715_23060223835_p071_triangle_area/p071_triangle_area_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260715_23060223835_p071_triangle_area/p071_triangle_area_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260715_23060223835_p071_triangle_area/p071_triangle_area_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260715_23060223835_p071_triangle_area -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260715_23060223835_p071_triangle_area/verify_20260715_23060223835_p071_triangle_area.c --no-exec-info`
- `coqc` passed in order for:
  - `deps/p071_triangle_area.v`
  - `p071_triangle_area_goal.v`
  - `p071_triangle_area_proof_auto.v`
  - `p071_triangle_area_proof_manual.v`
  - `p071_triangle_area_goal_check.v`

Final Result: Success
