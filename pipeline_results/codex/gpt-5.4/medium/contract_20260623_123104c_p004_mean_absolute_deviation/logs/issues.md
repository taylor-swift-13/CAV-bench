Reference implementation issue:
- The raw code used integer `abs` on a `float` difference. `../mid/humaneval/p004_mean_absolute_deviation.c` keeps the branch-on-`diff` rewrite so the C body still computes absolute deviation without `#include <math.h>`.

Contract repair for attempt 3:
- Removed the previous parser blocker `list R -> R`; the contract now only uses QCP example types already seen in official examples: `Z`, `list Z`, `Prop`, and `Assertion`.
- Reduced the Coq import in `../mid/humaneval/p004_mean_absolute_deviation.c` to the local companion module `p004_mean_absolute_deviation`.
- Kept the contract free of verify-stage `Inv` / `Assert` / `which implies` annotations and kept the root verification headers as bare includes.

Known modeling risk:
- The allowed QCP docs and `QCP_examples/QCP_demos_LLM` examples consulted in this run do not expose an official `FloatArray` builtin or a real-number contract pattern for `float *`.
- To remove the `R` parser failure and stay within parser-known annotation types, the current contract uses `IntArray::full(numbers, numbers_size, l)` plus a definition-only integer-domain companion predicate `mean_absolute_deviation_spec`.
- This is the narrowest contract-level proxy available from the allowed references, but it still needs an official rerun to confirm the QCP wellformed gate accepts the `float *` / `IntArray::full` combination.

RTE/UB audit:
- Added `0 < numbers_size` to exclude the zero-denominator case in both averages.
- Kept `Zlength(l) == numbers_size` to align the logical list with the readable input range.
- Relied on the array predicate to supply readable contiguous ownership for all `numbers[i]` accesses and to preserve the input buffer across the call.

Gate status:
- Fixed the prior `PT_LESS` include parser failure by keeping bare quoted headers only.
- Fixed the prior `Undefined identifier 'R'` failure by removing `R` from the C annotation surface.
- `gcc -fsyntax-only -I. ../mid/humaneval/p004_mean_absolute_deviation.c`: pass.
- `coqc ../mid/humaneval/p004_mean_absolute_deviation.v`: pass.
- `check_spec_wellformed`: unavailable in the current shell environment (`command not found`), so the official contract wellformed gate could not be executed locally.

Outstanding official gate to rerun:
- Stage: `contract-wellformed-gate`
- Generated C: `../mid/humaneval/p004_mean_absolute_deviation.c`
- Previous official failure 1: `unexpected PT_LESS, expecting PT_STRINGLIT`
- Previous official failure 2: `Undefined identifier 'R'`
- Attempt 3 removes both known parser blockers, but the runner still needs to confirm `well_formed`.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Generated C: `/home/yangfp/CAV/C/CAV/mid/humaneval/p004_mean_absolute_deviation.c`
- Detail: `symexec did not start: [1;31mfatal error: [0mCannot unify types fp32 and Z in /tmp/wf_vjxzjexf/p004_mean_absolute_deviation.c:17:1 Start to symbolic execution on program : /tmp/wf_vjxzjexf/p004_mean_absolute_deviation.c Start to parse strategies file int_array File Path: /home/yangfp/CAV/C/CAV/QualifiedCProgramming/QCP_`

The generated contract is not parseable by QCP symexec, so the pipeline must retry contract generation before eval or verify.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_123104c_p004_mean_absolute_deviation/logs/agent_stderr_20260623_125238.log`
- Detail: `external agent run exceeded remaining timeout budget of 506 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_123104c_p004_mean_absolute_deviation/logs/agent_stderr_20260623_125238.log`
- Detail: `external agent run exceeded remaining timeout budget of 506 seconds`
