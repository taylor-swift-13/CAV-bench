# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `762.02`
- Total tokens: input_tokens=`1889468`, output_tokens=`35978`, total_tokens=`1925446`, cached_input_tokens=`1749888`, reasoning_output_tokens=`25787`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 552.26 | 1645674 | 25277 | 1670951 | 1544192 | 17562 |
| eval | codex | gpt-5.4 | medium | Fail | 209.76 | 243794 | 10701 | 254495 | 205696 | 8225 |
| **total** |  |  |  |  | **762.02** | **1889468** | **35978** | **1925446** | **1749888** | **25787** |

