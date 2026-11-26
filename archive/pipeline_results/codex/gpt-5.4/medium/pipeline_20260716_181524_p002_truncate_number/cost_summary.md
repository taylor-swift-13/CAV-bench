# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `793.23`
- Total tokens: input_tokens=`2239601`, output_tokens=`28561`, total_tokens=`2268162`, cached_input_tokens=`2000512`, reasoning_output_tokens=`9883`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 516.98 | 1709221 | 19223 | 1728444 | 1542144 | 7263 |
| eval | codex | gpt-5.4 | medium | Success | 135.10 | 169842 | 3840 | 173682 | 150144 | 1471 |
| verify | codex | gpt-5.4 | medium | Fail | 141.15 | 360538 | 5498 | 366036 | 308224 | 1149 |
| **total** |  |  |  |  | **793.23** | **2239601** | **28561** | **2268162** | **2000512** | **9883** |

