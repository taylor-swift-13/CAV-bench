## Current issue

- stage: annotation / symexec
- file: `QCP_examples/CAV/verify_20260615_23425710371_p130_tri/verify_20260615_23425710371_p130_tri.c`
- blocking location: odd branch assignment `data[i] = data[i - 1] + data[i - 2] + 1 + (i + 1) / 2;`
- latest symexec error: `Assign Exec fail`

## What was tried

- Added a `for`-loop invariant that keeps:
  - `out->size == n0 + 1`
  - initialized prefix `data[0..i)` matches `sublist(0, i, tri_sequence(n0))`
  - suffix `data[i..n0+1)` remains `IntArray::undef_seg`
  - integer range facts for initialized prefix values
- Added branch-local asserts for:
  - even branch result range
  - odd branch result range
  - intermediate sum ranges
  - value links for `data[i - 1]` / `data[i - 2]`
- Checked `QCP_examples/QCP_demos_LLM/int_array.strategies` and confirmed a likely limitation:
  - reading once from a single `IntArray::seg` turns it into `missing_i`
  - there is no follow-up rule for a second read from the same `missing_i`
- Tried splitting the odd-branch prefix into smaller `IntArray::seg` chunks, then into explicit `store(..., I32, ...)` cells for `i - 2` and `i - 1`

## Relevant references read

- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum.c`
- `QCP_examples/LLM_bench/Algorithms/LongestIncreasingSubsequence/LongestIncreasingSubsequence.c`
- `QCP_examples/QCP_demos_LLM/int_array.strategies`

## Current assessment

- No confirmed `contract_program_mismatch_blocker`.
- The case is still blocked before VC generation.
- Most likely remaining gap is an annotation shape that lets symexec read two initialized cells from the partially initialized prefix and then write the next cell in the same statement.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260615_23425710371_p130_tri/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_23425710371_p130_tri/logs/agent_last_message_20260615_234257.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
