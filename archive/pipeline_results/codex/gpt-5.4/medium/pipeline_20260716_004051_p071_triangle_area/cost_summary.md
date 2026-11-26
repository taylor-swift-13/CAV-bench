# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1140.74`
- Total tokens: input_tokens=`4224545`, output_tokens=`50909`, total_tokens=`4275454`, cached_input_tokens=`3771520`, reasoning_output_tokens=`18437`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1019.42 | 4020080 | 45522 | 4065602 | 3604608 | 15856 |
| eval | codex | gpt-5.4 | medium | Fail | 121.32 | 204465 | 5387 | 209852 | 166912 | 2581 |
| **total** |  |  |  |  | **1140.74** | **4224545** | **50909** | **4275454** | **3771520** | **18437** |

