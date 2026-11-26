# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `390.27`
- Total tokens: input_tokens=`774912`, output_tokens=`15676`, total_tokens=`790588`, cached_input_tokens=`683904`, reasoning_output_tokens=`7241`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 276.37 | 615029 | 11371 | 626400 | 570112 | 5356 |
| eval | codex | gpt-5.4 | medium | Fail | 113.90 | 159883 | 4305 | 164188 | 113792 | 1885 |
| **total** |  |  |  |  | **390.27** | **774912** | **15676** | **790588** | **683904** | **7241** |

