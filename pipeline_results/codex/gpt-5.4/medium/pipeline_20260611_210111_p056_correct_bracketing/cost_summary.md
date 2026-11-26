# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2929.76`
- Total tokens: input_tokens=`29566973`, output_tokens=`81807`, total_tokens=`29648780`, cached_input_tokens=`29232512`, reasoning_output_tokens=`37860`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 466.16 | 1167420 | 19761 | 1187181 | 1095424 | 13939 |
| eval | codex | gpt-5.4 | medium | Success | 167.55 | 205557 | 6994 | 212551 | 183680 | 4925 |
| verify | codex | gpt-5.4 | medium | Fail | 2296.05 | 28193996 | 55052 | 28249048 | 27953408 | 18996 |
| **total** |  |  |  |  | **2929.76** | **29566973** | **81807** | **29648780** | **29232512** | **37860** |

