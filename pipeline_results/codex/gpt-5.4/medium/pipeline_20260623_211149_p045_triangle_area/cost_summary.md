# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1148.66`
- Total tokens: input_tokens=`3715823`, output_tokens=`53502`, total_tokens=`3769325`, cached_input_tokens=`3398784`, reasoning_output_tokens=`32219`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 783.23 | 2589645 | 36144 | 2625789 | 2382336 | 23352 |
| eval | codex | gpt-5.4 | medium | Success | 170.81 | 230020 | 8405 | 238425 | 194432 | 5843 |
| verify | codex | gpt-5.4 | medium | Fail | 194.62 | 896158 | 8953 | 905111 | 822016 | 3024 |
| **total** |  |  |  |  | **1148.66** | **3715823** | **53502** | **3769325** | **3398784** | **32219** |

