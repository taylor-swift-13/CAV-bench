# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `665.49`
- Total tokens: input_tokens=`1610797`, output_tokens=`19037`, total_tokens=`1629834`, cached_input_tokens=`1414144`, reasoning_output_tokens=`7077`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 474.26 | 1426719 | 14589 | 1441308 | 1281408 | 5120 |
| eval | codex | gpt-5.4 | medium | Fail | 191.23 | 184078 | 4448 | 188526 | 132736 | 1957 |
| **total** |  |  |  |  | **665.49** | **1610797** | **19037** | **1629834** | **1414144** | **7077** |

