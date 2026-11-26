# Issues

- Annotation qcp-mcp was unavailable to the annotation-subagent. The subagent produced a scratch candidate; main integrated it and used the prescribed `symexec` command as the available formal feedback gate.
- Initial symexec failures were annotation/resource issues:
  - Early return dropped live local permissions for `i` and `t`.
  - Loop assertions used invalid `out@pre` / `data@pre` references for locals allocated after function entry.
  - Reverse loop needed explicit `i` and `t` permissions plus direct bounds for both swapped indices.
- `goal_check.v` initially failed because 11 witness proofs were missing from the empty manual file. `vc-checking-subagent` classified all as proofable or needs-lemma; `vc-proving-subagent` completed helper-free scratch proofs, which were integrated into `p088_sort_array_proof_manual.v`.
- No contract/program mismatch was found.

References read:
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/QCP_demos_LLM/sortArray2.c`
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_lib.v`
