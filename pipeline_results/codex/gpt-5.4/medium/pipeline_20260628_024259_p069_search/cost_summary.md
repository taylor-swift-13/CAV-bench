# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `720.89`
- Total tokens: input_tokens=`1682594`, output_tokens=`35884`, total_tokens=`1718478`, cached_input_tokens=`1531008`, reasoning_output_tokens=`26189`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 466.23 | 1435120 | 22581 | 1457701 | 1313536 | 16066 |
| eval | codex | gpt-5.4 | medium | Fail | 254.66 | 247474 | 13303 | 260777 | 217472 | 10123 |
| **total** |  |  |  |  | **720.89** | **1682594** | **35884** | **1718478** | **1531008** | **26189** |

