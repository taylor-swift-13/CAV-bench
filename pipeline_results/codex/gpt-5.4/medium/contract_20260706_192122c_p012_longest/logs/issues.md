Issue 1: Problem statement vs. reference C mismatch

- The raw problem statement says the function should return `None` for an empty input vector.
- The provided reference C implementation returns the empty string literal `""`.
- The generated contract preserves the reference C semantics and models the empty-input branch as `__return == LitMap("")`.

RTE / UB audit

- Added `0 <= strings_size` and `Zlength(rows) == strings_size`, so the `for` loop does not access `strings[i]` out of bounds.
- Required `valid_string(Znth(k, strs, nil))` and `string_length(Znth(k, strs, nil)) < INT_MAX` for every input string, so each `strlen` call is safe and the cast to `int` is within range.
- Related concrete memory is tied to the logical strings through `Znth(k, rows, nil) == c_string(Znth(k, strs, nil))` and `CharPtrArray2::full(strings, strings_size, rows)`.
- No division, shifting, negation edge case, or accumulator overflow is present in the reference body once the above bounds hold.

Gate notes

- `check_spec_wellformed` could not be run in this environment because the command was not present in `PATH`.
- `coqc ../mid/humaneval/p012_longest.v` passed.
- `cc -fno-builtin -fsyntax-only -I../mid/humaneval ../mid/humaneval/p012_longest.c` passed.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/DLC/CAV-bench/mid/humaneval/p012_longest.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mUndefined identifier `string' in /tmp/wf_okeh3wm9/p012_longest.c:11:73 Start to symbolic execution on program : /tmp/wf_okeh3wm9/p012_longest.c Start to parse strategies file ptr_array2 File Path: /home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_LLM`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260706_192122c_p012_longest/logs/agent_stderr_20260706_193242.log`
- Detail: `external agent run exceeded remaining timeout budget of 1119 seconds`

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260706_192122c_p012_longest/logs/agent_stderr_20260706_193242.log`
- Detail: `external agent run exceeded remaining timeout budget of 1119 seconds`
