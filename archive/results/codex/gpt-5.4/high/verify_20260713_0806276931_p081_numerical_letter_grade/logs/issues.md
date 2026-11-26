# Issues

1. Symexec front-end rejects the staged file before annotation work because QCP does not accept angle-bracket includes in this mirror.
   Evidence:
   - Command: `linux-binary/symexec --goal-file=... --proof-auto-file=... --proof-manual-file=... --coq-logic-path=SimpleC.EE.CAV.verify_20260713_0806276931_p081_numerical_letter_grade -IQCP_examples/stdlib/ -slp QCP_examples/stdlib/ SimpleC.StdLib -IQCP_examples/QCP_demos_LLM/ -slp QCP_examples/QCP_demos_LLM/ SimpleC.EE.QCP_demos_LLM --input-file=QCP_examples/CAV/verify_20260713_0806276931_p081_numerical_letter_grade/verify_20260713_0806276931_p081_numerical_letter_grade.c --no-exec-info`
   - Error: `fatal error: bison: syntax error, unexpected PT_LESS, expecting PT_STRINGLIT`
   - Location: `verify_20260713_0806276931_p081_numerical_letter_grade.c:1:9`

2. After converting the C file to QCP-style includes and adding a minimal pointer-array contract, the symexec front-end still rejects direct by-value struct return handling.
   Evidence:
   - Error while trying annotated variants with `return out;`: `fatal error: cannot read value of program variable out(344): no matching data_at in current assertion`
   - Null-return branch location reached repeatedly around `verify_20260713_0806276931_p081_numerical_letter_grade.c:37-41`
   - Trying to mention `__return.data` / `__return.size` in the function `Ensure` also failed earlier with `fatal error: Cannot take the address of an rvalue`

3. A temporary workaround that bypassed direct struct-return materialization let symexec reach the real loop body, where the next blocker appeared: QCP cannot derive a readable resource for `grades[i]`.
   Evidence:
   - Error: `fatal error: Cannot derive the precondition of Memory Read.`
   - Location: `verify_20260713_0806276931_p081_numerical_letter_grade.c:61:4`
   - This is the first `grades[i]` read in the loop body.

4. Within the allowed read scope, no usable float-array resource model or float memory example was found to justify `grades[i]` reads.
   Read examples and docs used:
   - `QCP_examples/QCP_demos_LLM/2DIntPtrArray.c`
   - `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c`
   - `QCP_examples/QCP_demos_LLM/ptr_array2_def.h`
   - `QCP_examples/QCP_demos_tutorial/float.c`
   - `tutorial/T4-2 在规约或断言中使用新定义的分离逻辑谓词.md`
   - `QCP_examples/CAV/verify_20260713_0806276931_p081_numerical_letter_grade/ptr_array2_def.h`
   - `QCP_examples/CAV/verify_20260713_0806276931_p081_numerical_letter_grade/string.h`
   Searches in the allowed scopes found no `FloatArray`, `DoubleArray`, `store_float`, `store_double`, or float-memory `data_at` examples.

5. Current conclusion.
   - This is not a confirmed `contract_program_mismatch_blocker`.
   - The blocker is tool/model-side under the current QCP mirror boundaries: direct by-value struct return is rejected by symexec, and the available allowed libraries/examples do not expose a float-array memory predicate needed to justify `grades[i]` reads.
   - Stale generated `p081_numerical_letter_grade_{goal,proof_auto,proof_manual,goal_check}.v` files produced during failed exploratory attempts were removed after restoring the staged C file, so the mirror no longer contains inconsistent target artifacts.
