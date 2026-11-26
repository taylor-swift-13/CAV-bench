# Issues

- `qcp-mcp` was not available to the annotation subagent in this session. The annotation round returned `blocked` under the strict interactive rule, but static annotation-checking passed and main-owned symexec was used as the executable validation gate.
- First symexec after annotation failed at `return out;` with `Fail to Remove Memory Permission of i`. Root cause: the final full assertion dropped the live local variable `i`. Fix: added `i == len` to the final `Assert` before `return`.
- The first successful symexec preserved a pre-existing zero-byte `p027_filp_case_proof_manual.v` and warned that the manual proof file was not updated. Fix: preserved the zero-byte file under case `.tmp`, removed it from the formal path, and reran symexec to create the real manual skeleton.
- `proof_manual.v` generated seven manual obligations. VC checking found them semantically provable; the hardest proof was the final bridge from the list-level `flip_char` invariant to the string/ascii-based `problem_27_spec`.
- One final-check `goal_check.v` compile command was mistyped locally (`compcert_lib` path omitted). The corrected exact command was rerun and passed.

Reference material used:

- `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`

Final Result: Success
