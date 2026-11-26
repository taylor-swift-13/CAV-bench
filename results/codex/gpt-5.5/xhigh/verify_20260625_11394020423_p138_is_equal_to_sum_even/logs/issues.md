# Issues

## Manual return witnesses

- Symptom: `p138_is_equal_to_sum_even_proof_manual.v` was generated with three `Admitted` return witnesses.
- Scope: `p138_is_equal_to_sum_even_return_wit_1`, `_2`, `_3`.
- Diagnosis: all three obligations are pure postcondition proofs for `problem_138_spec n r := r <> 0 <-> 8 <= n /\ n mod 2 = 0`.
- Resolution: replaced all three `Admitted` blocks with real proofs using `pre_process`, `split_pure_spatial`, `cancel emp`, `unfold problem_138_spec`, `Z.rem_mod_eq_0`, and `lia`.

## Compile load-path collision

- Symptom: the first goal compile failed with a bare-module collision for `p138_is_equal_to_sum_even`.
- Key error: `Required library p138_is_equal_to_sum_even matches several files in path`.
- Cause: stale or inconsistent compiled `.vo` artifacts for a same-named bare dependency were visible under the recursive `examples` load path.
- Resolution: recompiled the active case dependency in the required command order, then reran the exact dependency-ordered `coqc` sequence successfully.

## Reverted annotation probe

- Symptom: a temporary attempt to inline the Coq spec through `Import Coq Definition ...` failed QCP parsing with `Unrecognized character: '('`.
- Resolution: restored the original `Require Import p138_is_equal_to_sum_even` annotation. No executable C or function contract change was kept.

## References Read

- Repo skill: `../skills/verify/SKILL.md`.
- QCP skills and docs: `verification-orchestrator`, `annotation-filling`, `annotation-checking`, `vc-checking`, `vc-proving`, `final-check`, including requested annotation, proof, and final-check docs.
- Related QCP examples checked for annotation/import style: `QCP_examples/QCP_demos_LLM` import examples.
