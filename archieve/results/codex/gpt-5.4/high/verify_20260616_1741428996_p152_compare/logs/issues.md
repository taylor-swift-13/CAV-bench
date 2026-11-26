# p152_compare issues

## Summary

- status: contract_program_mismatch_blocker
- case: `verify_20260616_1741428996_p152_compare`
- target function: `p152_compare`
- audit script: `SeparationLogic/examples/CAV/verify_20260616_1741428996_p152_compare/run_audit.sh`

## Evidence

1. The function contract for `p152_compare` requires, on return, all of the following in [verify_20260616_1741428996_p152_compare.c](../../../../QCP_examples/CAV/verify_20260616_1741428996_p152_compare/verify_20260616_1741428996_p152_compare.c):
   - `data != 0`
   - `output_size == game_size`
   - `IntArray::full(data, output_size, output_l)`

2. The executable body contains an explicit allocation-failure branch:
   - `out->data = malloc_int_array(n);`
   - `if (data == 0) { out->size = 0; return out; }`

3. Under ordinary C/malloc semantics, that branch returns a result with:
   - `data == 0`
   - `out->size == 0`
   - no output array resource matching `IntArray::full(data, output_size, output_l)`

4. Therefore the current function-level contract and the original program semantics disagree on allocation failure behavior. This is not repairable by loop invariant tuning or Rocq proof work alone.

## Symexec evidence

- First audit failure:
  - command: `linux-binary/symexec --goal-file=SeparationLogic/examples/CAV/verify_20260616_1741428996_p152_compare/p152_compare_goal.v --proof-auto-file=SeparationLogic/examples/CAV/verify_20260616_1741428996_p152_compare/p152_compare_proof_auto.v --proof-manual-file=SeparationLogic/examples/CAV/verify_20260616_1741428996_p152_compare/p152_compare_proof_manual.v --coq-logic-path=SimpleC.EE.CAV.verify_20260616_1741428996_p152_compare -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260616_1741428996_p152_compare/verify_20260616_1741428996_p152_compare.c --no-exec-info`
  - error: `Lack of assertions in some paths for the loop!`

- After multiple annotation attempts, symexec still failed before VC generation with:
  - error: `cannot find the program variable i(384) in assertion, please check the @pre or related which implies`
  - location: loop entry in [verify_20260616_1741428996_p152_compare.c](../../../../QCP_examples/CAV/verify_20260616_1741428996_p152_compare/verify_20260616_1741428996_p152_compare.c)

- That loop-entry issue is secondary. The main blocker remains the contract/program mismatch on allocation failure, because even a successful loop annotation would not reconcile the explicit `data == 0` return path with the current function postcondition.

## What was tried

- Added loop invariants in `seg/undef_seg` style, following:
  - `QCP_examples/QCP_demos_LLM/array_cases.c`
  - `QCP_examples/QCP_demos_LLM/array_auto.c`
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `QCP_examples/QCP_demos_human/sum.c`
  - `tutorial/T3-assertion-and-invariant.md`
- Used the staged spec in:
  - `SeparationLogic/examples/CAV/verify_20260616_1741428996_p152_compare/deps/p152_compare.v`
- Re-ran the required audit after each annotation change.

## Why this must return to Contract/user decision

- The runner forbids changing the function contract.
- The runner also forbids changing the executable C behavior.
- The current contract says successful non-null output is guaranteed.
- The original program explicitly contains a null-allocation early return path.
- Choosing which semantics is intended requires Contract/user decision, not more annotation/proof work.

Final Result: Fail
