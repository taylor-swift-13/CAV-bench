# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `255.50`
- Total tokens: input_tokens=`665159`, output_tokens=`10234`, total_tokens=`675393`, cached_input_tokens=`588160`, reasoning_output_tokens=`2783`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 176.83 | 532870 | 7059 | 539929 | 489600 | 1771 |
| eval | codex | gpt-5.4 | medium | Fail | 78.67 | 132289 | 3175 | 135464 | 98560 | 1012 |
| **total** |  |  |  |  | **255.50** | **665159** | **10234** | **675393** | **588160** | **2783** |

