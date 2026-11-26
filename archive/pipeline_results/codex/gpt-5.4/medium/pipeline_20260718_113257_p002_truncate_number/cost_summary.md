# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `639.72`
- Total tokens: input_tokens=`1987324`, output_tokens=`28439`, total_tokens=`2015763`, cached_input_tokens=`1764992`, reasoning_output_tokens=`8722`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 465.10 | 1515719 | 20633 | 1536352 | 1371392 | 7002 |
| eval | codex | gpt-5.4 | medium | Success | 67.77 | 108893 | 3063 | 111956 | 82816 | 1064 |
| verify | codex | gpt-5.4 | medium | Fail | 106.85 | 362712 | 4743 | 367455 | 310784 | 656 |
| **total** |  |  |  |  | **639.72** | **1987324** | **28439** | **2015763** | **1764992** | **8722** |

