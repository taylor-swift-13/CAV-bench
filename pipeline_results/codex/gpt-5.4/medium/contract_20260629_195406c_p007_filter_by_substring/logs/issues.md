RTE/UB audit:
- Replaced the struct return with a verification-friendly equivalent interface: the function now returns the freshly allocated `char **` result array and writes its logical length to `int *out_size`. This avoids QCP's unsupported `__return.field` contract form while preserving the problem-level output.
- Kept the deep-copy rewrite for matched strings so the returned rows have independent ownership from the input `strings` rows.
- Preconditions require `0 <= strings_size < INT_MAX`, `string_length(sub0) + 1 < INT_MAX`, and `rows_well_formed_7(rows, strings_size)`. The row predicate enforces that every input row is a valid NUL-terminated string with `string_length(payload) + 1 < INT_MAX`, which is sufficient for all `strlen`, `malloc_char_array(len + 1)`, and `strcpy` calls.
- The output-length pointer requires `has_int_permission(out_size)` so `*out_size = out_n` is defined.

Fixes applied after attempt 1:
- Removed the unsupported `__return.data` and `__return.size` projections from the function contract.
- Aligned helper string contracts with `CharArray::full(..., string_length(...) + 1, c_string(...))` so they match the row resources produced by `CharPtrArray2::full`.
- Added a definition-only companion definition for `strstr_result`, which was previously declared in C but not defined in the companion `.v`.

Gate status:
- Definition-only scan on `../mid/humaneval/p007_filter_by_substring.v`: passed (no `Axiom` / `Hypothesis` / `Parameter` / `Conjecture` / `Variable` / `Admitted` / `admit` / `Abort`)
- `coqc $(tr '\n' ' ' < _CoqProject) ../mid/humaneval/p007_filter_by_substring.v`: passed
- `gcc -fsyntax-only -I../mid/humaneval -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p007_filter_by_substring.c`: passed with only the expected builtin `strlen` warning
- `check_spec_wellformed ../mid/humaneval/p007_filter_by_substring.c`: unavailable in the local shell environment

Environment note:
- The active `qcp-8.20` switch exposes Coq tools, but it does not install `check_spec_wellformed`, `symexec`, or other QCP parser executables in `PATH` or in the switch `bin/` directory. I could not run the official wellformed gate locally for this reason.

## Contract Syntax Check Failure

- Stage: `contract-syntax-check`
- Exit code: `31`
- Detail: `input V failed to compile: /home/yangfp/CAV/DLC/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260629_195406c_p007_filter_by_substring/logs/input_v_coqc.log (coqc exit 1)`

The contract agent must fix this before eval or verify can start.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260629_195406c_p007_filter_by_substring/logs/agent_stderr_20260629_201626.log`
- Detail: `external agent run exceeded remaining timeout budget of 460 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260629_195406c_p007_filter_by_substring/logs/agent_stderr_20260629_201626.log`
- Detail: `external agent run exceeded remaining timeout budget of 460 seconds`
