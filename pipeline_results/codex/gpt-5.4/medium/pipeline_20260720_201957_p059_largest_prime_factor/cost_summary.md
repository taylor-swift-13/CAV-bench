# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `320.00`
- Total tokens: input_tokens=`1087046`, output_tokens=`14343`, total_tokens=`1101389`, cached_input_tokens=`977792`, reasoning_output_tokens=`6209`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 222.10 | 796019 | 10041 | 806060 | 725248 | 4413 |
| eval | codex | gpt-5.4 | medium | Fail | 97.90 | 291027 | 4302 | 295329 | 252544 | 1796 |
| **total** |  |  |  |  | **320.00** | **1087046** | **14343** | **1101389** | **977792** | **6209** |

