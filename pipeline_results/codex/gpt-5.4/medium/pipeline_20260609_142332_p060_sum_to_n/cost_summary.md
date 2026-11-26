# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1915.46`
- Total tokens: input_tokens=`9460565`, output_tokens=`57792`, total_tokens=`9518357`, cached_input_tokens=`9041536`, reasoning_output_tokens=`23132`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 357.34 | 1238151 | 11642 | 1249793 | 1165824 | 5268 |
| eval | codex | gpt-5.4 | medium | Success | 252.23 | 466261 | 8469 | 474730 | 345600 | 3959 |
| verify | codex | gpt-5.4 | medium | Success | 1305.89 | 7756153 | 37681 | 7793834 | 7530112 | 13905 |
| **total** |  |  |  |  | **1915.46** | **9460565** | **57792** | **9518357** | **9041536** | **23132** |

