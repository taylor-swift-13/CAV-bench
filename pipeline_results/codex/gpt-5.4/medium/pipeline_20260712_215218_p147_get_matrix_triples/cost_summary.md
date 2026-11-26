# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `350.83`
- Total tokens: input_tokens=`1009895`, output_tokens=`15586`, total_tokens=`1025481`, reasoning_output_tokens=`7087`, cached_input_tokens=`905728`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 212.07 | 769637 | 9812 | 779449 | 4612 | 705280 |
| eval | codex | gpt-5.4 | medium | Fail | 138.76 | 240258 | 5774 | 246032 | 2475 | 200448 |
| **total** |  |  |  |  | **350.83** | **1009895** | **15586** | **1025481** | **7087** | **905728** |

