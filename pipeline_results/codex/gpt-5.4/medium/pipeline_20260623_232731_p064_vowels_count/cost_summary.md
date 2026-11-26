# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2069.69`
- Total tokens: input_tokens=`25245838`, output_tokens=`77048`, total_tokens=`25322886`, cached_input_tokens=`24913280`, reasoning_output_tokens=`32131`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 329.70 | 816250 | 15634 | 831884 | 736768 | 9853 |
| eval | codex | gpt-5.4 | medium | Success | 114.06 | 188575 | 5240 | 193815 | 167936 | 3168 |
| verify | codex | gpt-5.4 | medium | Fail | 1625.93 | 24241013 | 56174 | 24297187 | 24008576 | 19110 |
| **total** |  |  |  |  | **2069.69** | **25245838** | **77048** | **25322886** | **24913280** | **32131** |

