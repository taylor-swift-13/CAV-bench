# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `515.95`
- Total tokens: input_tokens=`1018075`, output_tokens=`14936`, total_tokens=`1033011`, cached_input_tokens=`879616`, reasoning_output_tokens=`6325`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 279.21 | 821488 | 10970 | 832458 | 728576 | 5276 |
| eval | codex | gpt-5.4 | medium | Fail | 236.74 | 196587 | 3966 | 200553 | 151040 | 1049 |
| **total** |  |  |  |  | **515.95** | **1018075** | **14936** | **1033011** | **879616** | **6325** |

