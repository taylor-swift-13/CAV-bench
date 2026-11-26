# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1880.67`
- Total tokens: input_tokens=`17028329`, output_tokens=`84537`, total_tokens=`17112866`, reasoning_output_tokens=`44452`, cached_input_tokens=`16689792`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 574.74 | 1427582 | 28478 | 1456060 | 22231 | 1348224 |
| eval | codex | gpt-5.4 | medium | Success | 185.84 | 177854 | 9530 | 187384 | 7351 | 154240 |
| verify | codex | gpt-5.4 | medium | Fail | 1120.09 | 15422893 | 46529 | 15469422 | 14870 | 15187328 |
| **total** |  |  |  |  | **1880.67** | **17028329** | **84537** | **17112866** | **44452** | **16689792** |

