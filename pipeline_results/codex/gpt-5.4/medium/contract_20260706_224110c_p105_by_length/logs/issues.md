1. Official QCP runner gate is unavailable in this shell: `check_spec_wellformed` and `symexec` are not on `PATH`, so the wellformed gate could not be executed locally.

2. Attempt-3 repair summary:
   - Removed the non-runner-compatible `stddef.h` / `stdlib.h` includes from `../mid/humaneval/p105_by_length.c`; the file now uses only the required bare QCP headers.
   - Added local C declarations for `malloc`, `free`, and `qsort`, and replaced `size_t` / `NULL` usage with runner-neutral `unsigned long` / `0` forms.
   - Declared the logical symbols used by the contract directly in the C file: `Zlength`, `PtrArray::full`, `GlobalStrings`, `descending_filtered_digits`, and `digit_name_literal_ptrs`.
   - Kept the mid C contract verify-stage-free: no `Inv`, `Assert`, `which implies`, or `where` annotations remain in `../mid/humaneval/p105_by_length.c`.
   - Kept `../mid/humaneval/p105_by_length.v` definition-only.

3. RTE/UB audit captured by the precondition and postcondition:
   - `0 <= arr_size` excludes the negative-size path that would cast to a huge unsigned allocation size.
   - `arr_size <= INT_MAX / sizeof(int)` bounds the temporary `int` allocation.
   - `arr_size <= INT_MAX / sizeof(char *)` bounds the output pointer-array allocation.
   - `cmp_int` uses comparisons instead of subtraction, so it avoids signed-overflow in the comparator.
   - `0 <= __return.size <= arr_size` is recorded in the success postcondition branch.

4. Local gates for attempt 3:
   - `gcc -fsyntax-only -std=gnu99 -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p105_by_length.c`: pass
   - `coqc ../mid/humaneval/p105_by_length.v`: pass
   - `cd ../mid/humaneval && coqtop -quiet -Q . ''` with `Require Import p105_by_length.`: pass
   - definition-only scan on `../mid/humaneval/p105_by_length.v`: pass
   - verify-stage annotation scan on `../mid/humaneval/p105_by_length.c`: pass

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/DLC/CAV-bench/mid/humaneval/p105_by_length.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mUndefined identifier `string' in /tmp/wf_sp4a5nkn/p105_by_length.c:21:2 Start to symbolic execution on program : /tmp/wf_sp4a5nkn/p105_by_length.c Start to parse strategies file int_array File Path: /home/yangfp/CAV/DLC/CAV-bench/QualifiedCProgramming/QCP_examples/QCP_demos_L`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260706_224110c_p105_by_length/logs/agent_stderr_20260706_230502.log`
- Detail: `external agent run exceeded remaining timeout budget of 368 seconds`

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260706_224110c_p105_by_length/logs/agent_stderr_20260706_230502.log`
- Detail: `external agent run exceeded remaining timeout budget of 368 seconds`
