# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `796.76`
- Total tokens: input_tokens=`4074779`, output_tokens=`33697`, total_tokens=`4108476`, cached_input_tokens=`3889152`, reasoning_output_tokens=`11858`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 202.06 | 768087 | 8784 | 776871 | 715648 | 2983 |
| eval | codex | gpt-5.4 | medium | Success | 117.88 | 134373 | 4661 | 139034 | 115456 | 2603 |
| verify | codex | gpt-5.4 | medium | Fail | 476.82 | 3172319 | 20252 | 3192571 | 3058048 | 6272 |
| **total** |  |  |  |  | **796.76** | **4074779** | **33697** | **4108476** | **3889152** | **11858** |

