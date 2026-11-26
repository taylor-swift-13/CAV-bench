# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `403.33`
- Total tokens: input_tokens=`1151051`, output_tokens=`16102`, total_tokens=`1167153`, cached_input_tokens=`1054208`, reasoning_output_tokens=`4803`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 188.03 | 606975 | 8081 | 615056 | 577920 | 2638 |
| eval | codex | gpt-5.4 | medium | Success | 78.33 | 138263 | 2922 | 141185 | 120576 | 1061 |
| verify | codex | gpt-5.4 | medium | Fail | 136.97 | 405813 | 5099 | 410912 | 355712 | 1104 |
| **total** |  |  |  |  | **403.33** | **1151051** | **16102** | **1167153** | **1054208** | **4803** |

