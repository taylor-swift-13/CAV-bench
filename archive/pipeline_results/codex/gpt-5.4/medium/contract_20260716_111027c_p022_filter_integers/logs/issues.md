RTE/UB audit:
- Kept `0 <= values_size && values_size <= INT_MAX / 2` to exclude negative loop bounds and keep the allocation size arithmetic in range.
- Kept `Zlength(flat) == 2 * values_size` because the verification-friendly input model stores each value as two `int` cells: `(tag, payload)`.
- Kept `(forall (k : Z), (0 <= k && k < values_size) => (0 <= flat[2 * k] && flat[2 * k] <= 2))` so every observed tag is in the modeled range.
- Kept `(forall (k : Z), (0 <= k && k < values_size) => (INT_MIN <= flat[2 * k + 1] && flat[2 * k + 1] <= INT_MAX))` so every copied payload is in C `int` range.
- Kept the malloc-failure branch explicit as `__return.data == 0 && __return.size == 0`.

Semantics-preserving rewrite:
- Replaced the source-level `PyValue*` interface with the flat-memory interface `const int* values`, where each logical element occupies two consecutive integers `(tag, payload)`.
- This matches the actual fields the function reads, matches the allowed flat-struct reference pattern in `sort_point.c`, and avoids the QCP parser failures caused by trying to attach `IntArray::full` directly to a struct pointer.
- Kept the mathematical effect in companion predicate `FilterIntegersFlat`, defined in `../mid/humaneval/p022_filter_integers.v`.

Repair history:
- Attempt 1 failed because angle-bracket system headers are rejected by the QCP parser.
- Attempt 2 failed because quoted `stdlib.h` is not available in the contract gate search path.
- Attempt 3 failed because the anonymous `enum { ... };` declaration was rejected by the parser.
- Attempt 4 failed because `IntArray::full((int*)values, ...)` triggered `Cannot take the address of an rvalue`.
- Attempt 5 rewrote the input resource to avoid the cast, but `&values[0].type` still triggered the same parser family.
- Attempt 6 switched to `IntArray::full(values, 2 * values_size, flat)` in the positive-length branch.
- Attempt 7 removes the struct-typed parameter entirely in the mid C artifact and consumes the same flattened pair representation directly.

Path/setup notes:
- The requested annotation-filling doc filenames do not exist under those exact names in this repo revision. For this run, I used the current official replacements in the same directory: `annotation-guide.md`, `pure-proposition-predicates.md`, `array-string-guide.md`, and `qcp-reference-guide.md`.

Gate evidence:
- `gcc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p022_filter_integers.c` passed after the attempt 7 edit.
- `coqc ../mid/humaneval/p022_filter_integers.v` passed after the attempt 7 edit.
- The exact `check_spec_wellformed` wrapper is still not exposed in `PATH` in this shell, so I could not directly rerun it here.
- The existing workspace gate logs still report:
  - `logs/contract_annotation_gate.log`: `Contract annotation gate passed.`
  - `logs/contract_include_gate.log`: `Contract include gate passed.`

Result:
- The generated C keeps only function-level `Require` and `Ensure` annotations.
- The companion `../mid/humaneval/p022_filter_integers.v` remains definition-only.

Remaining blocker:
- This shell does not expose a runnable `check_spec_wellformed`, `qcp`, or `qcp-mcp` command, so I could not obtain the required final `check_spec_wellformed == well_formed` evidence for the attempt 7 artifact.
- The attempt 6 failure was `Cannot take the address of an rvalue`; attempt 7 specifically rewrites the interface to remove the struct-pointer/int-array mismatch that caused that parser failure, but that fix still needs confirmation from the official wellformed gate outside this shell.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/2.0.4/CAV-bench/mid/humaneval/p022_filter_integers.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mCannot take the address of an rvalue in /tmp/wf_1m92c7to/p022_filter_integers.c:21:0 Start to symbolic execution on program : /tmp/wf_1m92c7to/p022_filter_integers.c Start to parse strategies file int_array File Path: /home/yangfp/CAV/2.0.4/CAV-bench/QualifiedCProgramming/QCP`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260716_111027c_p022_filter_integers/logs/agent_stderr_20260716_113911.log`
- Detail: `external agent run exceeded remaining timeout budget of 76 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260716_111027c_p022_filter_integers/logs/agent_stderr_20260716_113911.log`
- Detail: `external agent run exceeded remaining timeout budget of 76 seconds`
