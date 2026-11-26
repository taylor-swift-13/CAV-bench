- Retry 3 fixed the retry-2 `fp32`/`Z` unification failure by removing direct equalities between `__return` and logical list elements such as `ys[l_size / 2]`. The postcondition now keeps the mathematical effect in `Permutation(xs, ys)` plus nondecreasing `ys`, and constrains the returned `float` only through post-state C expressions over the sorted array:
  - odd length: `__return == (float)l[l_size / 2]`
  - even length: `__return == (((float)l[(l_size / 2) - 1]) + ((float)l[l_size / 2])) / 2.0f`
- The stale optional companion file `input/p047_median.v` from retry 1 was removed. No `../mid/humaneval/p047_median.v` artifact is used in this run.
- RTE/UB audit for the current contract and implementation:
  - `1 <= l_size` guarantees all array reads in the return logic are in bounds, and makes the even branch imply `2 <= l_size`.
  - `l_size < INT_MAX` keeps loop counters and updates such as `i + 1`, `j + 1`, and `l_size / 2` within signed-int range.
  - `IntArray::full(l, l_size, xs)` provides the full writable array resource required by the insertion-sort loop and the post-state median reads.
  - The even-case average casts each operand to `float` before addition, so the source code does not introduce signed-int overflow in that expression.
- Structural contract checks on `../mid/humaneval/p047_median.c`:
  - only function-level `Require` / `Ensure` annotations remain;
  - no `Inv`, `Assert`, `which implies`, or `where`;
  - root verification headers are still bare includes with their canonical names.
- Local gate results available from this shell:
  - `logs/contract_include_gate.log`: passed
  - `logs/contract_annotation_gate.log`: passed
  - `gcc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p047_median.c`: passed
- Remaining external gate status:
  - `check_spec_wellformed` is not available in the current shell environment (`command -v check_spec_wellformed` returned non-zero), so the exact QCP wellformed gate still needs an external rerun on this candidate.
- Remaining semantic limitation carried over from earlier attempts:
  - the current `mid` artifact still models the input as `int *` / `IntArray::full`, while the raw HumanEval statement presents `float *`. This candidate therefore matches the existing integer-array adaptation, not arbitrary non-integer inputs.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/C/CAV/mid/humaneval/p047_median.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mCannot unify types fp32 and Z in /tmp/wf_nnani2h9/p047_median.c:28:1 Start to symbolic execution on program : /tmp/wf_nnani2h9/p047_median.c Start to parse strategies file int_array File Path: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/QCP_examples/QCP_demos_LLM/int_array.s`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_213058c_p047_median/logs/agent_stderr_20260623_215534.log`
- Detail: `external agent run exceeded remaining timeout budget of 323 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_213058c_p047_median/logs/agent_stderr_20260623_215534.log`
- Detail: `external agent run exceeded remaining timeout budget of 323 seconds`
