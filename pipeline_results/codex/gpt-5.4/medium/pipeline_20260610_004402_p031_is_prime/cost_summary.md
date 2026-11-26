# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `463.34`
- Total tokens: input_tokens=`1524696`, output_tokens=`15867`, total_tokens=`1540563`, cached_input_tokens=`1425664`, reasoning_output_tokens=`4735`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 320.46 | 1354766 | 10894 | 1365660 | 1282176 | 2843 |
| eval | codex | gpt-5.4 | medium | Fail | 142.88 | 169930 | 4973 | 174903 | 143488 | 1892 |
| **total** |  |  |  |  | **463.34** | **1524696** | **15867** | **1540563** | **1425664** | **4735** |

