# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `571.31`
- Total tokens: input_tokens=`1578448`, output_tokens=`24597`, total_tokens=`1603045`, cached_input_tokens=`1378176`, reasoning_output_tokens=`11764`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 454.91 | 1433079 | 20120 | 1453199 | 1273472 | 9667 |
| eval | codex | gpt-5.4 | medium | Fail | 116.40 | 145369 | 4477 | 149846 | 104704 | 2097 |
| **total** |  |  |  |  | **571.31** | **1578448** | **24597** | **1603045** | **1378176** | **11764** |

