## Issues

- symexec initially failed at `verify_20260617_205512371_p005_intersperse.c:33` with `Assign Exec fail`.
  Cause: the loop wrote two cells per iteration, but the annotation exposed neither the written prefix semantics nor the remaining `undef` suffix after the delimiter write.
  Fix: added a predicate-first loop invariant over the output prefix plus two local `Assert` blocks to expose the intermediate prefix/suffix resource split.

- first generated Coq goal failed to compile because the C file imported bare `p005_intersperse`, but the staged `deps/` directory was empty.
  Fix: replaced the bare import with a case-local Coq lib import
  `SimpleC.EE.CAV.verify_20260617_205512371_p005_intersperse.p005_intersperse_lib`
  and added `p005_intersperse_lib.v` with the mathematical `intersperse_list` definition.

- audit then failed with `contract changed`.
  Cause: I had temporarily strengthened the function-level `Ensure`.
  Fix: restored the original function contract exactly and kept the verification progress in loop-local annotations and manual witness proofs instead.

- `goal_check` failed because `proof_manual.v` was empty and `proof_auto.v` did not provide
  `proof_of_p005_intersperse_entail_wit_1`,
  `proof_of_p005_intersperse_entail_wit_3`,
  `proof_of_p005_intersperse_entail_wit_4`,
  `proof_of_p005_intersperse_return_wit_1`.
  Fix: filled those four witness proofs in `p005_intersperse_proof_manual.v`.

## References Read

- repo skill: `../skills/verify/SKILL.md`
- QCP skills: `verification-orchestrator`, `annotation-filling`, `annotation-checking`, `vc-checking`, `vc-proving`, `final-check`
- QCP docs: `spec-quality-checklist.md`, `annotation-rules.md`, `predicate-first-annotation.md`, `common-annotation-errors.md`, `vc-proving/docs/{use-notes,separation-logic-whole-proof-tactics,reference-cases}.md`, `final-check/docs/{coq-compilation,admitted-review-and-cleanup,symexec-refresh,use-notes}.md`
- examples used for style/patterns:
  `QCP_examples/LLM_bench/Engineering/string/strcpy.c`
  `SeparationLogic/examples/LLM_bench/Engineering/string/strcpy_proof_manual.v`
  `QCP_examples/QCP_demos_LLM/array_auto.c`
  `SeparationLogic/examples/QCP_demos_LLM/int_array_strategy_proof.v`

## Residual Note

- `logs/.tmp` is still present because the current runtime keeps files there open; case-local Coq `.tmp` backups and `.aux` files were removed.

Final Result: Success
