# Issues

## 1. Initial symexec failure

- Symptom: `linux-binary/symexec` failed on `QCP_examples/CAV/verify_20260718_04025631428_p077_iscuber/verify_20260718_04025631428_p077_iscuber.c`.
- Error: `Error: Lack of assertions in some paths for the loop!` at the `iscuber` loop.
- Resolution: added a loop invariant to the active annotated C and reran symexec inside the active QCP mirror.

## 2. Arithmetic VC shape after first invariant

- Symptom: the first generated witness set left awkward arithmetic safety/entail obligations around `i * i * i`.
- Resolution: backed up the generated `.v` files under `SeparationLogic/examples/CAV/verify_20260718_04025631428_p077_iscuber/.tmp/`, strengthened the loop invariant with explicit square/cube bounds and tightened `i <= 1290`, then reran symexec on Friday, July 17, 2026.

## 3. Manual proof work

- `SeparationLogic/examples/CAV/verify_20260718_04025631428_p077_iscuber/p077_iscuber_proof_manual.v` was regenerated and completed.
- The manual work focused on:
  - generated split-goal lemmas for the loop-step entailment;
  - `problem_77_spec_z a_pre 0` from loop exit;
  - `problem_77_spec_z a_pre 1` from the successful cube hit branch.
- The final manual file contains no `Admitted.`, `Abort.`, or `Axiom`.

## 4. References consulted

- `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`

## 5. Final check status

- Symexec succeeded in the active mirror.
- Dependency-ordered Coq compilation succeeded for:
  - `deps/p077_iscuber.v`
  - `p077_iscuber_goal.v`
  - `p077_iscuber_proof_auto.v`
  - `p077_iscuber_proof_manual.v`
  - `p077_iscuber_goal_check.v`

Final Result: Success
