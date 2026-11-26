# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `276.15`
- Total tokens: input_tokens=`736477`, output_tokens=`8706`, total_tokens=`745183`, cached_input_tokens=`661888`, reasoning_output_tokens=`1717`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 156.67 | 490517 | 5063 | 495580 | 448768 | 1063 |
| eval | codex | gpt-5.4 | medium | Fail | 119.48 | 245960 | 3643 | 249603 | 213120 | 654 |
| **total** |  |  |  |  | **276.15** | **736477** | **8706** | **745183** | **661888** | **1717** |

