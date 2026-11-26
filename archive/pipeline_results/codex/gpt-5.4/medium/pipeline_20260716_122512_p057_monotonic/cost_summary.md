# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1483.31`
- Total tokens: input_tokens=`6973077`, output_tokens=`63007`, total_tokens=`7036084`, cached_input_tokens=`6631168`, reasoning_output_tokens=`22573`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 642.26 | 1781949 | 27489 | 1809438 | 1590272 | 9710 |
| eval | codex | gpt-5.4 | medium | Success | 75.22 | 136249 | 3149 | 139398 | 119552 | 832 |
| verify | codex | gpt-5.4 | medium | Fail | 765.83 | 5054879 | 32369 | 5087248 | 4921344 | 12031 |
| **total** |  |  |  |  | **1483.31** | **6973077** | **63007** | **7036084** | **6631168** | **22573** |

