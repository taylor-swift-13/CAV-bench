# Issues

## 1. Symexec failed on missing loop annotation

- Symptom: `linux-binary/symexec` failed with `Error: Lack of assertions in some paths for the loop!` at `verify_20260714_22280427590_p083_starts_one_ends.c:23:4`.
- Root cause: the `for (i=2; i<n; i++) out=out*10;` loop had no `Inv Assert`.
- Fix: added a loop invariant in `QCP_examples/CAV/verify_20260714_22280427590_p083_starts_one_ends/verify_20260714_22280427590_p083_starts_one_ends.c`:
  - `n == n@pre`
  - `2 <= n && n <= 9`
  - `2 <= i && i <= n`
  - `out == 18 * Zpow(10, i - 2)`

## 2. `proof_manual.v` was pre-existing and empty

- Symptom: symexec reported `Warning: manual proof file not updated. file open failed or file already exists.`
- Root cause: the staged `p083_starts_one_ends_proof_manual.v` already existed as an empty file, so symexec did not regenerate the manual skeleton.
- Fix: filled the missing manual lemmas directly in `SeparationLogic/examples/CAV/verify_20260714_22280427590_p083_starts_one_ends/p083_starts_one_ends_proof_manual.v`:
  - `proof_of_starts_one_ends_safety_wit_8`
  - `proof_of_starts_one_ends_entail_wit_2`
  - `proof_of_starts_one_ends_return_wit_1`
  - `proof_of_starts_one_ends_return_wit_2`

## 3. Coq proof repair details

- `goal_check.v` initially failed because `proof_manual.v` did not provide the required module fields.
- During proof development:
  - `safety_wit_8` needed `pre_process; entailer!` before reducing the pure arithmetic goal.
  - `entail_wit_2` needed `replace (i + 1 - 2) with (Z.succ (i - 2))` before `rewrite Z.pow_succ_r`.
  - `return_wit_1` was stabilized by avoiding brute-force case splitting and instead using `Z2Nat.inj_lt`, `Z2Nat.inj_mul`, `Z2Nat.inj_pow`, and `Z2Nat.inj_sub`.

## 4. References actually read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `tutorial/T3-6 循环语句的符号执行.md`
- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
- QCP skill/docs explicitly required by the runner prompt under `.agents/skills/...`

## 5. Final status notes

- No `contract_program_mismatch_blocker` was found.
- `proof_auto.v` still contains QCP-generated `Admitted.` items and `goal.v` still contains generated `Axiom` declarations; these are expected generated artifacts in the QCP flow and `goal_check.v` compiled successfully with the completed `proof_manual.v`.

Final Result: Success
