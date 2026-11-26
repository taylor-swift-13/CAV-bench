RTE/UB audit:

- Required `0 <= values_size` so the loop bound and logical array length are non-negative.
- Required `values_size <= INT_MAX / 2` so the flattened logical view `IntArray::full((int*)values, 2 * values_size, raw)` stays within signed-int bounds.
- Removed the angle-bracket system headers and the `size_t` cast from `malloc(...)`; the previous retry feedback showed QCP's parser stopping at line 1 column 9 on the first `<...>` include.
- The contract allows allocator failure explicitly: `*out_data == 0 && *out_size == 0`.
- The current checkout does not contain the user-listed annotation-filling doc filenames under `.agents/skills/annotation-filling/docs/`; the closest current equivalents were used instead:
  `annotation-guide.md`, `pure-proposition-predicates.md`, `array-string-guide.md`,
  `qcp-reference-guide.md`, and the listed correct/incorrect examples.
- The provided output C path did not exist before this run; `../mid/humaneval/p022_filter_integers.c` and companion `../mid/humaneval/p022_filter_integers.v` were created.
- The previous attempt's wellformed failure was caused before symexec started; this retry removes both likely parser triggers: struct-field access on `__return` and the mismatched six-word `PyValue` flattening model.
- The verification-friendly contract rewrites the API from struct return to out-parameters `int** out_data, int* out_size`. This preserves the observable result while avoiding QCP's unsupported `__return.field` shape for aggregate returns.
- The verification model shrinks `PyValue` to the two fields the function actually reads, `type` and `i`; dropped fields `d` and `s` are observationally irrelevant to this function and were only making the input memory model unsound.
- `coqc ../mid/humaneval/p022_filter_integers.v` passes after simplifying the companion definitions.
- `check_spec_wellformed` is still unavailable in this shell on July 16, 2026 (`/bin/bash: line 1: check_spec_wellformed: command not found`), so the QCP wellformed gate could not be rerun from this environment.

No additional issues encountered.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/2.0.4/CAV-bench/mid/humaneval/p022_filter_integers.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mCannot take the address of an rvalue in /tmp/wf_wb5l2sf5/p022_filter_integers.c:27:0 Start to symbolic execution on program : /tmp/wf_wb5l2sf5/p022_filter_integers.c Start to parse strategies file int_array File Path: /home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.
