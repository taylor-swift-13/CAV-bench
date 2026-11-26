1. Verification-friendly rewrite: the raw `const PyValue *values` input was normalized to two parallel arrays, `types` and `int_values`. This preserves the observable behavior because `p022_filter_integers` only checks the tag and copies the integer payload when the tag is `PY_INT`; the double and string payloads are irrelevant to the returned integer list.

2. RTE/UB audit: the contract requires `0 <= values_size && values_size <= INT_MAX / 4`, `Zlength(tys) == values_size`, `Zlength(ints) == values_size`, and `(forall (k: Z), (0 <= k && k < values_size) => 0 <= tys[k] && tys[k] <= 2)`. These facts rule out negative allocation size, keep `values_size * sizeof(int)` within signed-`int` range, and make every `types[i]`, `int_values[i]`, and `out.data[out.size]` access in-bounds.

3. Retry fixes applied for attempt 4:
   - Replaced the preprocessor tag macros with a plain `enum`, because the QCP parser in attempt 3 rejected `#define` at the contract wellformed stage.
   - Moved the loop-index declaration out of `for (int i = ...)` into a separate `int i;` declaration to stay within the conservative syntax subset already used by `QCP_examples/QCP_demos_LLM`.
   - Reconfirmed that `../mid/humaneval/p022_filter_integers.c` keeps only the required bare verification headers, with no angle-bracket includes, no `limits.h` / `stdlib.h` root headers, and no verify-stage `Inv` / `Assert` / `which implies` / `where` annotations.

4. Spec-quality note: the mathematical effect is carried by `filter_integer_values`, and that symbol is defined in the definition-only companion file `../mid/humaneval/p022_filter_integers.v`.

5. Local gate status after the attempt-4 edit:
   - `cc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p022_filter_integers.c`: pass
   - `coqc ../mid/humaneval/p022_filter_integers.v`: pass
   - Verify-stage annotation scan on `../mid/humaneval/p022_filter_integers.c`: pass
   - Definition-only forbidden-token scan on `../mid/humaneval/p022_filter_integers.v`: pass
   - No `#define` scan on `../mid/humaneval/p022_filter_integers.c`: pass
   - No angle-bracket include scan on `../mid/humaneval/p022_filter_integers.c`: pass
   - No forbidden root-header / `for (int ...)` scan on `../mid/humaneval/p022_filter_integers.c`: pass

6. Official gate gap: `check_spec_wellformed` is still not available as a callable command in this shell, so the exact QCP wellformed gate could not be rerun locally here. The contract has been updated specifically to remove the three parser blockers reported across attempts 1 to 3: angle-bracket headers, missing root std headers, and preprocessor `#define` lines.

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_153902c_p022_filter_integers/logs/agent_stderr_20260623_160304.log`
- Detail: `external agent run exceeded remaining timeout budget of 357 seconds`

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/contract_20260623_153902c_p022_filter_integers/logs/agent_stderr_20260623_160304.log`
- Detail: `external agent run exceeded remaining timeout budget of 357 seconds`
