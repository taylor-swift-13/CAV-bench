# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1402.22`
- Total tokens: input_tokens=`10026661`, output_tokens=`61957`, total_tokens=`10088618`, reasoning_output_tokens=`29975`, cached_input_tokens=`9767424`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 240.86 | 872895 | 11339 | 884234 | 4414 | 810880 |
| eval | codex | gpt-5.4 | medium | Success | 58.69 | 131828 | 2361 | 134189 | 476 | 102144 |
| verify | codex | gpt-5.4 | medium | Fail | 1102.67 | 9021938 | 48257 | 9070195 | 25085 | 8854400 |
| **total** |  |  |  |  | **1402.22** | **10026661** | **61957** | **10088618** | **29975** | **9767424** |

