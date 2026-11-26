# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1100.81`
- Total tokens: input_tokens=`9068077`, output_tokens=`47932`, total_tokens=`9116009`, reasoning_output_tokens=`17206`, cached_input_tokens=`8831872`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 269.20 | 617169 | 11919 | 629088 | 5398 | 569728 |
| eval | codex | gpt-5.4 | medium | Success | 67.82 | 137612 | 2783 | 140395 | 704 | 120064 |
| verify | codex | gpt-5.4 | medium | Success | 763.79 | 8313296 | 33230 | 8346526 | 11104 | 8142080 |
| **total** |  |  |  |  | **1100.81** | **9068077** | **47932** | **9116009** | **17206** | **8831872** |

