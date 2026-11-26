# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `543.74`
- Total tokens: input_tokens=`1252896`, output_tokens=`24314`, total_tokens=`1277210`, cached_input_tokens=`1164544`, reasoning_output_tokens=`12885`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 438.92 | 1072820 | 19629 | 1092449 | 1012352 | 11069 |
| eval | codex | gpt-5.4 | medium | Fail | 104.82 | 180076 | 4685 | 184761 | 152192 | 1816 |
| **total** |  |  |  |  | **543.74** | **1252896** | **24314** | **1277210** | **1164544** | **12885** |

