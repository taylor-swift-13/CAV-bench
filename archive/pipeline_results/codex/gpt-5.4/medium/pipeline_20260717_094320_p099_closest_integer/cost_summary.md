# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `833.09`
- Total tokens: input_tokens=`2460894`, output_tokens=`36038`, total_tokens=`2496932`, cached_input_tokens=`2279808`, reasoning_output_tokens=`18380`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 703.90 | 2249843 | 31796 | 2281639 | 2116480 | 16786 |
| eval | codex | gpt-5.4 | medium | Fail | 129.19 | 211051 | 4242 | 215293 | 163328 | 1594 |
| **total** |  |  |  |  | **833.09** | **2460894** | **36038** | **2496932** | **2279808** | **18380** |

