# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2192.21`
- Total tokens: input_tokens=`8518508`, output_tokens=`52612`, total_tokens=`8571120`, reasoning_output_tokens=`13864`, cached_input_tokens=`8243584`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1186.00 | 1161941 | 12992 | 1174933 | 4091 | 1100544 |
| eval | codex | gpt-5.4 | medium | Success | 70.22 | 159385 | 2573 | 161958 | 228 | 118400 |
| verify | codex | gpt-5.4 | medium | Fail | 935.99 | 7197182 | 37047 | 7234229 | 9545 | 7024640 |
| **total** |  |  |  |  | **2192.21** | **8518508** | **52612** | **8571120** | **13864** | **8243584** |

