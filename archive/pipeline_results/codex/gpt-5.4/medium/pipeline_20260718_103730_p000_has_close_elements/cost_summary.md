# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1609.94`
- Total tokens: input_tokens=`6144306`, output_tokens=`70995`, total_tokens=`6215301`, cached_input_tokens=`5694720`, reasoning_output_tokens=`24208`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1509.73 | 5975027 | 66702 | 6041729 | 5546112 | 22247 |
| eval | codex | gpt-5.4 | medium | Fail | 100.21 | 169279 | 4293 | 173572 | 148608 | 1961 |
| **total** |  |  |  |  | **1609.94** | **6144306** | **70995** | **6215301** | **5694720** | **24208** |

