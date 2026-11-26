# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2394.42`
- Total tokens: input_tokens=`27098134`, output_tokens=`81520`, total_tokens=`27179654`, reasoning_output_tokens=`33860`, cached_input_tokens=`26719104`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 505.45 | 3069679 | 21297 | 3090976 | 13224 | 2946560 |
| eval | codex | gpt-5.4 | medium | Success | 93.63 | 130736 | 4347 | 135083 | 2678 | 106752 |
| verify | codex | gpt-5.4 | medium | Success | 1795.34 | 23897719 | 55876 | 23953595 | 17958 | 23665792 |
| **total** |  |  |  |  | **2394.42** | **27098134** | **81520** | **27179654** | **33860** | **26719104** |

