# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1239.73`
- Total tokens: input_tokens=`4450737`, output_tokens=`46743`, total_tokens=`4497480`, cached_input_tokens=`4160256`, reasoning_output_tokens=`17568`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1147.09 | 4314062 | 42880 | 4356942 | 4054016 | 16208 |
| eval | codex | gpt-5.4 | medium | Fail | 92.64 | 136675 | 3863 | 140538 | 106240 | 1360 |
| **total** |  |  |  |  | **1239.73** | **4450737** | **46743** | **4497480** | **4160256** | **17568** |

