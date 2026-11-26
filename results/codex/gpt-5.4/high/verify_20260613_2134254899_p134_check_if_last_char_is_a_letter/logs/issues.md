## Issues

- `symexec` initially failed at `strlen(txt)` with `Cannot derive the precondition of function strlen` at `verify_20260613_2134254899_p134_check_if_last_char_is_a_letter.c:50`.
  Fixed by adding the call-site instantiation `/*@ where l = l, n = len */`, matching the official `QCP_examples/QCP_demos_LLM/kmp_rel.c` pattern for `strlen`.

- `goal_check.v` then failed because `proof_manual.v` was empty and `VC_Correctness` was missing `proof_of_p134_check_if_last_char_is_a_letter_return_wit_1`.
  Fixed by proving the ten `return_wit_*` obligations in `p134_check_if_last_char_is_a_letter_proof_manual.v`.

- Proof-side alignment issue: the generated return VCs mix facts about `app(l, cons(0, nil))` with the spec over `l`.
  Fixed inside the manual witness proofs by rewriting the appended-string `Znth` facts onto the list-level spec facts only where needed.

- Reference cases/docs actually used:
  - `QCP_examples/QCP_demos_LLM/kmp_rel.c`
  - `QCP_examples/LLM_bench/Engineering/string/strlen.c`
  - `QCP_examples/LLM_bench/Engineering/string/search.c`
  - `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v`
  - `SeparationLogic/examples/LLM_bench/Engineering/string/search_proof_manual.v`
  - `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`

- Residual cleanup note:
  - case-local `.tmp` scratch under the Coq case directory was removed
  - `logs/.tmp/.../lock` is runner-created and remained busy when `rmdir` was attempted
  - `deps/.p134_check_if_last_char_is_a_letter.aux` was left untouched because the prompt marks `deps/` read-only

Final Result: Success
