# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2030.08`
- Total tokens: input_tokens=`11110761`, output_tokens=`73327`, total_tokens=`11184088`, cached_input_tokens=`10754560`, reasoning_output_tokens=`35974`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 504.65 | 1730916 | 21542 | 1752458 | 1620864 | 12806 |
| eval | codex | gpt-5.4 | medium | Success | 245.23 | 387552 | 9643 | 397195 | 308352 | 6063 |
| verify | codex | gpt-5.4 | medium | Fail | 1280.20 | 8992293 | 42142 | 9034435 | 8825344 | 17105 |
| **total** |  |  |  |  | **2030.08** | **11110761** | **73327** | **11184088** | **10754560** | **35974** |

