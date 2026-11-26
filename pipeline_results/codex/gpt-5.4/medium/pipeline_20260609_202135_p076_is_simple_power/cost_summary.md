# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `377.83`
- Total tokens: input_tokens=`740718`, output_tokens=`11406`, total_tokens=`752124`, cached_input_tokens=`644224`, reasoning_output_tokens=`3081`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 209.97 | 441492 | 6891 | 448383 | 395008 | 2124 |
| eval | codex | gpt-5.4 | medium | Fail | 167.86 | 299226 | 4515 | 303741 | 249216 | 957 |
| **total** |  |  |  |  | **377.83** | **740718** | **11406** | **752124** | **644224** | **3081** |

