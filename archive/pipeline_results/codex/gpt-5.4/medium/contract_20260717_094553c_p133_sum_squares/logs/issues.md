- `check_spec_wellformed` is not available on `PATH` in this environment, so the required runner gate could not be executed.
- `opam exec -- check_spec_wellformed ../mid/humaneval/p133_sum_squares.c` also failed because the command is not installed in the active OPAM switch.
- `coqc -Q ../mid '' ../mid/humaneval/p133_sum_squares.v` passed after aligning the companion definitions with QCP float surface types.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/2.0.4/CAV-bench/mid/humaneval/p133_sum_squares.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mbison: syntax error, unexpected PT_FLOAT, expecting PT_LPAREN or PT_LBRACE or PT_TIDENT or PT_IDENT in /tmp/wf_kw0yad0y/p133_sum_squares.c:5:22 Start to symbolic execution on program : /tmp/wf_kw0yad0y/p133_sum_squares.c`

- Root cause: the C annotation declared `he_ceil_spec : float -> Z -> Prop`, but QCP `Extern Coq` signatures use `fp32` / `fp64`, not the bare token `float`.
- Repair: changed the stub contract to `he_ceil_spec : fp64 -> Z -> Prop` and updated the companion `.v` to define `fp32` / `fp64` notations and use them consistently in the exported predicates.
- RTE/UB audit: the function is read-only over `lst`; the remaining arithmetic risk is signed `int` overflow in the accumulated sum, which is excluded by `p133_sum_squares_pre(l)` requiring `0 <= square_sum cs <= int_max`.
- Existing task-local logs still show `Contract include gate passed.` and `Contract annotation gate passed.`
