# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `373.76`
- Total tokens: input_tokens=`1071394`, output_tokens=`14302`, total_tokens=`1085696`, cached_input_tokens=`966784`, reasoning_output_tokens=`5017`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 282.85 | 875250 | 10395 | 885645 | 823424 | 4119 |
| eval | codex | gpt-5.4 | medium | Fail | 90.91 | 196144 | 3907 | 200051 | 143360 | 898 |
| **total** |  |  |  |  | **373.76** | **1071394** | **14302** | **1085696** | **966784** | **5017** |

