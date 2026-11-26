# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `565.95`
- Total tokens: input_tokens=`1214284`, output_tokens=`13868`, total_tokens=`1228152`, reasoning_output_tokens=`4782`, cached_input_tokens=`1106816`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 329.87 | 1044733 | 10042 | 1054775 | 3406 | 955264 |
| eval | codex | gpt-5.4 | medium | Fail | 236.08 | 169551 | 3826 | 173377 | 1376 | 151552 |
| **total** |  |  |  |  | **565.95** | **1214284** | **13868** | **1228152** | **4782** | **1106816** |

