# Issues

- Reference reads used for this case:
  - `../skills/verify/SKILL.md`
  - `.agents/skills/verification-orchestrator/SKILL.md`
  - `.agents/skills/annotation-filling/SKILL.md`
  - `.agents/skills/annotation-checking/SKILL.md`
  - `.agents/skills/vc-checking/SKILL.md`
  - `.agents/skills/group-worker-proving/SKILL.md`
  - `.agents/skills/final-check/SKILL.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/annotation-filling/docs/annotation-guide.md`
  - `.agents/skills/annotation-filling/docs/pure-proposition-predicates.md`
  - `.agents/skills/annotation-filling/docs/array-string-guide.md`
  - `.agents/skills/group-worker-proving/docs/coq-tooling-policy.md`
  - `.agents/skills/group-worker-proving/docs/separation-logic-whole-proof-tactics.md`
  - `.agents/skills/group-worker-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/group-worker-proving/docs/pure-proposition-proof-patterns.md`
  - `.agents/skills/group-worker-proving/docs/reference-cases.md`
  - `.agents/skills/final-check/docs/final-check-guide.md`
  - `QCP_examples/QCP_demos_LLM/simple_arith/add.c`

- QCP parser issue on staged annotated C:
  - Symptom: `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`
  - Location: `QCP_examples/CAV/verify_20260713_04214628602_p045_triangle_area/verify_20260713_04214628602_p045_triangle_area.c:1:9`
  - Cause: angle-bracket system headers in the staged annotated C are not accepted by this QCP parser.
  - Repair applied: removed unused system headers and kept only `verification_stdlib.h` / `verification_list.h`.

- contract_program_mismatch_blocker
  - Failure gate: symbolic execution
  - Command:
    - `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260713_04214628602_p045_triangle_area/p045_triangle_area_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260713_04214628602_p045_triangle_area/p045_triangle_area_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260713_04214628602_p045_triangle_area/p045_triangle_area_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260713_04214628602_p045_triangle_area -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_04214628602_p045_triangle_area/verify_20260713_04214628602_p045_triangle_area.c --no-exec-info`
  - Current semantic contract attempt:
    - `Ensure __return == (a * h) * 0.5 && emp`
  - Current blocker error:
    - `fatal error: Cannot unify types real and fp32`
    - Location: `QCP_examples/CAV/verify_20260713_04214628602_p045_triangle_area/verify_20260713_04214628602_p045_triangle_area.c:5:0`
  - Additional diagnostic attempts:
    - Changing the contract literal to `0.5f` moved past the `real`/`fp32` mismatch, but with the original body `return (a*h)*0.5;` symexec failed with `Unsupported cast from type float to floating-point type`.
    - Normalizing the body to `return (a * h) * 0.5f;` still did not unblock a correct contract: symexec failed with `invalid type in FpTerm_str`.
    - Replacing the arithmetic postcondition with an abstract external predicate over float arguments also failed: `error in var_in_term, invalid term type`.
    - Weakening the contract to `Ensure emp` allowed symexec to finish, and the full dependency-ordered `coqc` sequence then passed.
  - Why this is a blocker and not a proof gap:
    - The original program semantics are a floating-point result computed from `float` inputs.
    - Any semantically meaningful postcondition that mentions the float result, or even an abstract predicate over float values, causes QCP symexec to fail before usable VC generation.
    - The only contract form that this mirror can currently verify is the degenerate safety-only `Ensure emp`, which does not preserve the function's result semantics.
    - Therefore this case cannot be completed by further annotation or proof editing inside the allowed workspace. It must return to Contract/user decision because the required functional contract conflicts with the float-term support of the current QCP verification path.
  - Relevant paths:
    - Annotated C: `QCP_examples/CAV/verify_20260713_04214628602_p045_triangle_area/verify_20260713_04214628602_p045_triangle_area.c`
    - Active Coq dir: `SeparationLogic/examples/CAV/verify_20260713_04214628602_p045_triangle_area`
    - Read-only deps: `SeparationLogic/examples/CAV/verify_20260713_04214628602_p045_triangle_area/deps/p045_triangle_area.v`

- Diagnostic evidence retained in mirror:
  - The generated target `.v` files under `SeparationLogic/examples/CAV/verify_20260713_04214628602_p045_triangle_area/` come from the diagnostic `Ensure emp` run that was used to confirm the toolchain itself works when float semantics are removed from the contract.
  - They are intentionally left only as evidence of the narrowed blocker; they are stale with respect to the restored semantic contract attempt above.

Final Result: Fail
