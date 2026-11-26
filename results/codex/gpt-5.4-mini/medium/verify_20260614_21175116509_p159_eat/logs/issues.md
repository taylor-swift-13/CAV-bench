# Issues

## p159_eat

- Initial state: `p159_eat.c` already had the intended contract, but `p159_eat_proof_manual.v` was the generated skeleton with `Admitted` placeholders.
- Main proof issue: the generated manual obligations split into three pure safety witnesses and two return witnesses.
- Safety witnesses:
  - `p159_eat_safety_wit_6`
  - `p159_eat_safety_wit_10`
  - `p159_eat_safety_wit_12`
  - Fix: `pre_process`, `split_pures`, unfold `problem_159_pre`, destruct the nested conjunction, then `dump_pre_spatial; lia`.
- Return witnesses:
  - `p159_eat_return_wit_1`
  - `p159_eat_return_wit_2`
  - Fix: split the spatial proof with `split_pure_spatial`, build the 2-cell array via `IntArray.seg_single` in reverse index order, merge with `IntArray.seg_merge_to_full`, normalize the offset/list expression, then discharge the pure branch with `problem_159_spec`.
- Final validation:
  - `symexec` succeeded.
  - dependency-ordered `coqc` succeeded for `deps/p159_eat.v`, `p159_eat_goal.v`, `p159_eat_proof_auto.v`, `p159_eat_proof_manual.v`, and `p159_eat_goal_check.v`.
  - `run_audit.sh` returned 0.

Final Result: Success
