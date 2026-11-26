# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `391.86`
- Total tokens: input_tokens=`803285`, output_tokens=`11184`, total_tokens=`814469`, cached_input_tokens=`673792`, reasoning_output_tokens=`2712`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 197.66 | 500825 | 6237 | 507062 | 413824 | 1781 |
| eval | codex | gpt-5.4 | medium | Fail | 194.20 | 302460 | 4947 | 307407 | 259968 | 931 |
| **total** |  |  |  |  | **391.86** | **803285** | **11184** | **814469** | **673792** | **2712** |

