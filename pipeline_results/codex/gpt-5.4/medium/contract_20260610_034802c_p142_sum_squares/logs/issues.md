# Contract Issues

- RTE/UB audit: the contract requires `list_int_range(lv)` for all reads, `transformed_entries_safe(lv)` so every executed `lst[i] * lst[i]` and `lst[i] * lst[i] * lst[i]` stays within signed-`int` range, and `transformed_prefix_sum_bounded(lv, lst_size0)` so `sum += ...` never overflows on any loop prefix.
- Contract design note: a companion `.v` file was needed to define the mathematical transformed-sum specification and the prefix/range predicates, while keeping the C contract at the function-contract level only.
- Gate result: `check_spec_wellformed` returned `well_formed` with `symexec_exit=1`, which is acceptable because symbolic execution started and the contract parsed successfully.
- Gate result: the verify-annotation scan passed, so `mid/humaneval/p142_sum_squares.c` contains no verify-stage `Inv`/`Assert`/`which implies` annotations.
- Gate result: the bare-include audit passed for the required verification headers.
- Gate result: definition-only audit on `mid/humaneval/p142_sum_squares.v` found no forbidden assumptions or proof stubs.
- Gate result: `coqc` compiled `mid/humaneval/p142_sum_squares.v` successfully.
