1. Restart feedback from attempt 1 is addressed in the current `../mid/humaneval/p007_filter_by_substring.c`.
   - The file now uses only bare quoted verification headers.
   - There are no angle-bracket system includes.

2. Restart feedback from attempt 2 is addressed in the current `../mid/humaneval/p007_filter_by_substring.c`.
   - Removed `/*@ include strategies "ptr_array.strategies" */`.
   - The previous wellformed blocker was a missing runner-side strategies file, so the contract now avoids any manual strategies-file dependency.

3. RTE/UB audit for the current contract:
   - `0 <= strings_size && strings_size < INT_MAX` bounds the loop counter and `out.size`.
   - `Zlength(ptrs) == strings_size` and `Zlength(strs) == strings_size` align the pointer array with the logical string list.
   - `PtrArray::full(strings, strings_size, ptrs)` covers each `strings[i]` read.
   - `StringPool(ptrs, strs)` and `store_string(substring, sub)` model valid NUL-terminated input strings.
   - The spec intentionally excludes aliasing between different input string buffers, and also excludes aliasing between `substring` and any input string, because these resources are separated by `*`.
   - Allocation failure is preserved by the `__return.data == 0 && __return.size == 0` postcondition branch.

4. Local checks completed in this run:
   - `gcc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p007_filter_by_substring.c`: passed.
   - verify-stage annotation scan on `../mid/humaneval/p007_filter_by_substring.c`: passed.
   - definition-only scan on `../mid/humaneval/p007_filter_by_substring.v`: passed.
   - `coqc $(cat _CoqProject) ../mid/humaneval/p007_filter_by_substring.v`: passed.

5. Remaining limitation:
   - The exact official `check_spec_wellformed` entrypoint is not exposed as a standalone shell command in this environment, so I could not rerun that exact gate directly from the public shell.
   - The concrete blocker reported by attempt 2 has been removed, so the contract is ready for the official pipeline to rerun the wellformed gate.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_130104c_p007_filter_by_substring/logs/agent_stderr_20260623_132535.log`
- Detail: `external agent run exceeded remaining timeout budget of 329 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_130104c_p007_filter_by_substring/logs/agent_stderr_20260623_132535.log`
- Detail: `external agent run exceeded remaining timeout budget of 329 seconds`
