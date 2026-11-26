# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1374.70`
- Total tokens: input_tokens=`2000077`, output_tokens=`43439`, total_tokens=`2043516`, cached_input_tokens=`1723776`, reasoning_output_tokens=`16649`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1239.16 | 1880052 | 38675 | 1918727 | 1644416 | 14463 |
| eval | codex | gpt-5.4 | medium | Fail | 135.54 | 120025 | 4764 | 124789 | 79360 | 2186 |
| **total** |  |  |  |  | **1374.70** | **2000077** | **43439** | **2043516** | **1723776** | **16649** |

