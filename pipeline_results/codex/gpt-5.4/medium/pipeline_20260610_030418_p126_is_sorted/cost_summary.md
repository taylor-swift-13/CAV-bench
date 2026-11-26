# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1417.16`
- Total tokens: input_tokens=`8408982`, output_tokens=`49017`, total_tokens=`8457999`, cached_input_tokens=`8112256`, reasoning_output_tokens=`24540`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 284.50 | 1072292 | 8962 | 1081254 | 1002368 | 3050 |
| eval | codex | gpt-5.4 | medium | Success | 95.37 | 286334 | 3164 | 289498 | 237056 | 286 |
| verify | codex | gpt-5.4 | medium | Fail | 1037.29 | 7050356 | 36891 | 7087247 | 6872832 | 21204 |
| **total** |  |  |  |  | **1417.16** | **8408982** | **49017** | **8457999** | **8112256** | **24540** |

