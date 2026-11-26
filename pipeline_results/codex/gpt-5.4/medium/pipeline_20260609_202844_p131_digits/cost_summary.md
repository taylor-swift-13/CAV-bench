# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1915.73`
- Total tokens: input_tokens=`16328718`, output_tokens=`62897`, total_tokens=`16391615`, cached_input_tokens=`16013056`, reasoning_output_tokens=`27391`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 192.60 | 418214 | 6720 | 424934 | 382208 | 1271 |
| eval | codex | gpt-5.4 | medium | Success | 120.76 | 191915 | 3652 | 195567 | 144768 | 854 |
| verify | codex | gpt-5.4 | medium | Fail | 1602.37 | 15718589 | 52525 | 15771114 | 15486080 | 25266 |
| **total** |  |  |  |  | **1915.73** | **16328718** | **62897** | **16391615** | **16013056** | **27391** |

