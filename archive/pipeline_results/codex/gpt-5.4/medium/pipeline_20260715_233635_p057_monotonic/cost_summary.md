# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1366.63`
- Total tokens: input_tokens=`6599718`, output_tokens=`58817`, total_tokens=`6658535`, cached_input_tokens=`6249984`, reasoning_output_tokens=`21110`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 767.99 | 3644258 | 31999 | 3676257 | 3420160 | 10968 |
| eval | codex | gpt-5.4 | medium | Success | 69.21 | 157828 | 2810 | 160638 | 128128 | 599 |
| verify | codex | gpt-5.4 | medium | Fail | 529.43 | 2797632 | 24008 | 2821640 | 2701696 | 9543 |
| **total** |  |  |  |  | **1366.63** | **6599718** | **58817** | **6658535** | **6249984** | **21110** |

