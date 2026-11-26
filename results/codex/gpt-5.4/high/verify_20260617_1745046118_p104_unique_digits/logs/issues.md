## Issues

1. `symexec` initially failed in `has_only_odd_digits_int` with `Lack of assertions in some paths for the loop!`.
Resolution: added a loop invariant carrying `value == value@pre`, `0 <= num <= value`, `u` as a boolean flag, and `odd_digit_scan_state(value, num, u)`.

2. The main `for` loop in `p104_unique_digits` initially lacked an invariant for the output prefix/resource split.
Resolution: added an invariant over `output_l`, `output_size == Zlength(output_l)`, `unique_digits_prefix(input_l, i, output_l)`, `IntArray::seg(data, 0, output_size, output_l)`, `IntArray::undef_seg(data, output_size, x_size)`, and preserved input/output struct resources.

3. First regenerated manual VC set still had an annotation-level pure obligation (`p104_unique_digits_partial_solve_wit_4_pure`) because the loop invariant did not carry forward the precondition facts needed at the call site.
Resolution: extended the main loop invariant with `x_size == Zlength(input_l)`, `0 <= x_size && x_size < INT_MAX`, and `problem_104_pre(input_l)`.

4. `symexec` did not refresh `p104_unique_digits_proof_manual.v` while an older empty file already existed.
Resolution: backed up the current generated `.v` files into case `.tmp/`, removed the stale empty `p104_unique_digits_proof_manual.v`, and reran `symexec` to regenerate the manual skeleton.

5. During proving, scratch/manual compilation initially imported an outdated compiled `p104_unique_digits_goal.vo` from before the last `symexec` refresh.
Resolution: recompiled the current official `p104_unique_digits_goal.v` and `p104_unique_digits_proof_auto.v` before continuing proof work.

6. Several generated witness scripts needed adaptation to the actual goal ordering/names.
Resolution: completed all 11 witness proofs in `p104_unique_digits_proof_manual.v` using existing deps lemmas only:
- `odd_scan_even_quot`
- `odd_scan_odd_quot`
- `only_odd_digits_done`
- `has_even_digit_done`
- `unique_digits_prefix_add_step`
- `unique_digits_prefix_skip_step`
- `problem_104_spec_of_sorted`
- `problem_104_pre_Znth`

## References Read

- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `tutorial/T3-assertion-and-invariant.md`
- QCP skill/docs required by the prompt under `.agents/skills/verification-orchestrator/`, `.agents/skills/annotation-filling/`, `.agents/skills/annotation-checking/`, `.agents/skills/vc-checking/`, `.agents/skills/vc-proving/`, and `.agents/skills/final-check/`

## Residual Notes

- `logs/.tmp/.agents` and `logs/.tmp/.codex` remain because they are environment-owned busy mount points, not case artifacts created by this run.
