# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1381.84`
- Total tokens: input_tokens=`13163031`, output_tokens=`40203`, total_tokens=`13203234`, cached_input_tokens=`12760960`, reasoning_output_tokens=`13885`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 214.78 | 535034 | 8866 | 543900 | 471808 | 4734 |
| eval | codex | gpt-5.4 | medium | Success | 92.24 | 122536 | 2761 | 125297 | 93952 | 790 |
| verify | codex | gpt-5.4 | medium | Success | 1074.82 | 12505461 | 28576 | 12534037 | 12195200 | 8361 |
| **total** |  |  |  |  | **1381.84** | **13163031** | **40203** | **13203234** | **12760960** | **13885** |

