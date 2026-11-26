# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1035.98`
- Total tokens: input_tokens=`3609594`, output_tokens=`43719`, total_tokens=`3653313`, cached_input_tokens=`3279488`, reasoning_output_tokens=`19149`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 927.64 | 3469732 | 39586 | 3509318 | 3157376 | 17216 |
| eval | codex | gpt-5.4 | medium | Fail | 108.34 | 139862 | 4133 | 143995 | 122112 | 1933 |
| **total** |  |  |  |  | **1035.98** | **3609594** | **43719** | **3653313** | **3279488** | **19149** |

