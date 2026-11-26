Issue log for `p099_closest_integer`

1. Initial state
The active Coq mirror only contained `deps/p099_closest_integer.v` and `run_audit.sh`; the generated target files were absent.
Resolution: ran the exact runner-provided `linux-binary/symexec ...` command from the `QualifiedCProgramming` root to generate `p099_closest_integer_goal.v`, `p099_closest_integer_proof_auto.v`, `p099_closest_integer_proof_manual.v`, and `p099_closest_integer_goal_check.v`.

2. Generated manual proof skeleton
`SeparationLogic/examples/CAV/verify_20260717_14323226543_p099_closest_integer/p099_closest_integer_proof_manual.v` contained `Abort.` split-goal diagnostics and `Admitted.` for six safety witnesses and five return witnesses.
Resolution: replaced the generated skeleton with direct proofs for:
- `proof_of_closest_integer_safety_wit_1`
- `proof_of_closest_integer_safety_wit_2`
- `proof_of_closest_integer_safety_wit_4`
- `proof_of_closest_integer_safety_wit_6`
- `proof_of_closest_integer_safety_wit_9`
- `proof_of_closest_integer_safety_wit_12`
- `proof_of_closest_integer_return_wit_1`
- `proof_of_closest_integer_return_wit_2`
- `proof_of_closest_integer_return_wit_3`
- `proof_of_closest_integer_return_wit_4`
- `proof_of_closest_integer_return_wit_5`

3. Coq proof repair iteration 1
Symptom: `coqc` reported `Attempt to save an incomplete proof` in `proof_of_closest_integer_safety_wit_1`.
Cause: the safety witnesses needed explicit pure-goal splitting after `pre_process`.
Resolution: rewrote the safety witnesses to use `split_pures` and `dump_pre_spatial`, then discharged the arithmetic with `lia`.

4. Coq proof repair iteration 2
Symptom: `coqc` reported a unification failure for `emp |-- ... && emp` in `proof_of_closest_integer_return_wit_1`.
Cause: the return witnesses need `entailer!` to clear the trailing `emp` before the pure arithmetic step.
Resolution: changed the return witnesses back to `pre_process; entailer!; ...`.

5. Coq proof repair iteration 3
Symptom: `coqc` reported `Unknown scope delimiting key denominator_pre`.
Cause: raw `%` notation in the proof script was parsed as a scope marker.
Resolution: switched proof-side remainder expressions to explicit `Z.rem numerator_pre denominator_pre`.

Reference files consulted during repair:
- `tutorial/T3-4 条件分支语句与控制流相关的符号执行.md`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/Always_pos_proof_manual.v`
- QCP skill/docs requested by the runner prompt, including annotation/proof/final-check workflow docs.

Final verification status:
- symexec: passed
- deps compile: passed
- goal compile: passed
- proof_auto compile: passed
- proof_manual compile: passed
- goal_check compile: passed
- final manual-proof scan: clean

Final Result: Success
