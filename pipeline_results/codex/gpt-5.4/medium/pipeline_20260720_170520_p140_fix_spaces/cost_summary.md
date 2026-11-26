# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1058.09`
- Total tokens: input_tokens=`10041769`, output_tokens=`45366`, total_tokens=`10087135`, reasoning_output_tokens=`19464`, cached_input_tokens=`9741952`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 248.05 | 980049 | 11199 | 991248 | 4548 | 921088 |
| eval | codex | gpt-5.4 | medium | Success | 60.29 | 107513 | 2619 | 110132 | 1115 | 93568 |
| verify | codex | gpt-5.4 | medium | Fail | 749.75 | 8954207 | 31548 | 8985755 | 13801 | 8727296 |
| **total** |  |  |  |  | **1058.09** | **10041769** | **45366** | **10087135** | **19464** | **9741952** |

