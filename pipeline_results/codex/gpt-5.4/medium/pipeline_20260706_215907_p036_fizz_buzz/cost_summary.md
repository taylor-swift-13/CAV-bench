# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1615.32`
- Total tokens: input_tokens=`14240711`, output_tokens=`68054`, total_tokens=`14308765`, reasoning_output_tokens=`32538`, cached_input_tokens=`13948416`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 319.83 | 628277 | 15309 | 643586 | 10483 | 580352 |
| eval | codex | gpt-5.4 | medium | Success | 182.10 | 179518 | 9235 | 188753 | 6490 | 146048 |
| verify | codex | gpt-5.4 | medium | Fail | 1113.39 | 13432916 | 43510 | 13476426 | 15565 | 13222016 |
| **total** |  |  |  |  | **1615.32** | **14240711** | **68054** | **14308765** | **32538** | **13948416** |

