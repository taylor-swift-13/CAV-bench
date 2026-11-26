RTE/UB audit:
- Kept `0 <= lst_size && lst_size <= INT_MAX / 8` so the top-level pointer-array allocation `lst_size * sizeof(char *)` stays within the intended machine-int model.
- Required each input row to be a NUL-terminated digit string, with `1 <= Zlength(row) <= INT_MAX`, last byte `0`, and every earlier byte in `[48, 57]`; this makes `strlen(lst[i])` safe and bounds `odd_count` by the payload length.
- Kept direct decimal conversion instead of `sprintf`/`memcpy`, so the contract only needs explicit stubs for `strlen` and `malloc`.
- The local digit buffer is size `16`; this is sufficient because `odd_count <= INT_MAX - 1`, hence its decimal encoding uses at most 10 digits.
- The output row length is `52 + 4 * digit_count`, so every per-row `malloc(out_len + 1)` request stays within `INT_MAX` under the same bounds.

Parser/wellformed repair:
- Kept the postcondition shape `exists ret_data, ret_data == __return.data && CharPtrArray2::full(ret_data, lst_size, odd_count_rows(rows))` so the spatial predicate does not take a struct-return field access directly as its pointer argument.
- Removed the local template array initialization entirely. The function now writes the fixed template with explicit character assignments and only splices in the decimal digits at the four replacement sites. This directly addresses the earlier wellformed failure that occurred at the function-body start around the local template initialization.

Behavioral note:
- The raw reference implementation can return partial results on allocation failure. This contract keeps the total HumanEval-style functional model by assuming successful allocations via the `malloc` stub and omitting those failure branches.

Gate status:
- `cc -fsyntax-only -fno-builtin-strlen -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p113_odd_count.c`: passed.
- `coqc ../mid/humaneval/p113_odd_count.v`: passed.
- `rg -n "Inv Assert|/\\*@ Assert|which implies| where " ../mid/humaneval/p113_odd_count.c`: passed with no verify-stage annotations found.
- `rg -n "Axiom|Hypothesis|Parameter|Conjecture|Variable|Admitted|admit|Abort" ../mid/humaneval/p113_odd_count.v`: passed with no definition-only violations found.
- Official `check_spec_wellformed`: not runnable from the current local environment snapshot. The executable was not found via direct `PATH`, `opam exec`, or the current opam-switch `bin` directory, so the exact official gate could not be executed locally in this run.

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260706_230942c_p113_odd_count/logs/agent_stderr_20260706_233148.log`
- Detail: `external agent run exceeded remaining timeout budget of 473 seconds`

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/contract_20260706_230942c_p113_odd_count/logs/agent_stderr_20260706_233148.log`
- Detail: `external agent run exceeded remaining timeout budget of 473 seconds`
