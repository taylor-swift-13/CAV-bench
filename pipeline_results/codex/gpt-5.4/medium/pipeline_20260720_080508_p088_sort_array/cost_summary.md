# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1080.62`
- Total tokens: input_tokens=`7522182`, output_tokens=`48317`, total_tokens=`7570499`, reasoning_output_tokens=`21052`, cached_input_tokens=`7285248`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 311.90 | 993760 | 14335 | 1008095 | 7269 | 942464 |
| eval | codex | gpt-5.4 | medium | Success | 82.16 | 144412 | 3685 | 148097 | 1726 | 101120 |
| verify | codex | gpt-5.4 | medium | Fail | 686.56 | 6384010 | 30297 | 6414307 | 12057 | 6241664 |
| **total** |  |  |  |  | **1080.62** | **7522182** | **48317** | **7570499** | **21052** | **7285248** |

