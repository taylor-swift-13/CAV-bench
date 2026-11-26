# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1089.30`
- Total tokens: input_tokens=`4119036`, output_tokens=`48940`, total_tokens=`4167976`, cached_input_tokens=`3852800`, reasoning_output_tokens=`28920`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 235.79 | 986583 | 10320 | 996903 | 894080 | 4166 |
| eval | codex | gpt-5.4 | medium | Success | 80.95 | 133574 | 3373 | 136947 | 88832 | 1174 |
| verify | codex | gpt-5.4 | medium | Fail | 772.56 | 2998879 | 35247 | 3034126 | 2869888 | 23580 |
| **total** |  |  |  |  | **1089.30** | **4119036** | **48940** | **4167976** | **3852800** | **28920** |

