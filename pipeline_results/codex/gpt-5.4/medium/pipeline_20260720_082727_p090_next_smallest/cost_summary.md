# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1386.16`
- Total tokens: input_tokens=`9251718`, output_tokens=`57001`, total_tokens=`9308719`, reasoning_output_tokens=`24976`, cached_input_tokens=`8976640`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 259.17 | 816962 | 11528 | 828490 | 6226 | 757888 |
| eval | codex | gpt-5.4 | medium | Success | 61.94 | 107171 | 2428 | 109599 | 932 | 98176 |
| verify | codex | gpt-5.4 | medium | Fail | 1065.05 | 8327585 | 43045 | 8370630 | 17818 | 8120576 |
| **total** |  |  |  |  | **1386.16** | **9251718** | **57001** | **9308719** | **24976** | **8976640** |

