# Contract Issues

## Prior Failure

- Stage: `contract-syntax-check`
- Exit code: `32`
- Detail: `missing generated C: /home/yangfp/CAV/2.0.4/CAV-bench/mid/humaneval/p009_rolling_max.c`

Resolved by generating `../mid/humaneval/p009_rolling_max.c`.

## QCP Docs Availability

- The required QCP docs under `.agents/skills/annotation-checking/docs/` and `.agents/skills/annotation-filling/docs/` are absent in this checkout at the exact paths specified by the task.
- Proceeded using the mandated repo-level skill plus local QCP example files that are present in this workspace.

## RTE/UB Audit

- `numbers_size` is constrained to `0 <= numbers_size < INT_MAX` so loop indexing and `++i` stay within signed-int range.
- `out_size == numbers_size` ensures writes `out[i]` stay within the allocated output extent.
- `IntArray::full(numbers, numbers_size, l)` and `IntArray::undef_full(out, out_size)` provide the required readable/writable array resources.
- The contract requires separate array resources for `numbers` and `out`; this is stricter than the raw C implementation, which may also work for some aliasing cases, but keeps the contract well-formed and explicit.

## Gate Results

- `gcc -fsyntax-only -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p009_rolling_max.c` passed.
- `linux-binary/symexec --input-file ../mid/humaneval/p009_rolling_max.c -IQCP_examples/QCP_demos_LLM --no-coq-gen --no-exec-info -s 1` parsed the function contract and body, then failed at loop verification with `Lack of assertions in some paths for the loop!`, which is expected because contract-stage output must not contain verify-stage `Inv`/`Assert` annotations.
- A standalone `check_spec_wellformed` executable is not present on `PATH` and was not found under the current root directories `linux-binary`, `SeparationLogic`, or `QCP_examples`.
