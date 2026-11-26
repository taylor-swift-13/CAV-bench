# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2039.25`
- Total tokens: input_tokens=`8932699`, output_tokens=`90636`, total_tokens=`9023335`, cached_input_tokens=`8326400`, reasoning_output_tokens=`55281`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1429.37 | 5697539 | 62565 | 5760104 | 5254656 | 39761 |
| eval | codex | gpt-5.4 | medium | Success | 202.00 | 205580 | 10270 | 215850 | 179712 | 7754 |
| verify | codex | gpt-5.4 | medium | Fail | 407.88 | 3029580 | 17801 | 3047381 | 2892032 | 7766 |
| **total** |  |  |  |  | **2039.25** | **8932699** | **90636** | **9023335** | **8326400** | **55281** |

