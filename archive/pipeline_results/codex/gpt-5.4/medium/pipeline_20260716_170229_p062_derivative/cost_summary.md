# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1801.84`
- Total tokens: input_tokens=`4786779`, output_tokens=`53452`, total_tokens=`4840231`, cached_input_tokens=`4200704`, reasoning_output_tokens=`19341`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1644.47 | 4618613 | 49833 | 4668446 | 4069504 | 18247 |
| eval | codex | gpt-5.4 | medium | Fail | 157.37 | 168166 | 3619 | 171785 | 131200 | 1094 |
| **total** |  |  |  |  | **1801.84** | **4786779** | **53452** | **4840231** | **4200704** | **19341** |

