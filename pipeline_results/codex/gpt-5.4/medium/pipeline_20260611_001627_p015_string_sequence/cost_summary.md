# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1390.38`
- Total tokens: input_tokens=`8156909`, output_tokens=`51969`, total_tokens=`8208878`, cached_input_tokens=`7903488`, reasoning_output_tokens=`26656`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 379.32 | 1305152 | 14192 | 1319344 | 1247872 | 7923 |
| eval | codex | gpt-5.4 | medium | Success | 85.52 | 122930 | 2914 | 125844 | 106240 | 1015 |
| verify | codex | gpt-5.4 | medium | Fail | 925.54 | 6728827 | 34863 | 6763690 | 6549376 | 17718 |
| **total** |  |  |  |  | **1390.38** | **8156909** | **51969** | **8208878** | **7903488** | **26656** |

