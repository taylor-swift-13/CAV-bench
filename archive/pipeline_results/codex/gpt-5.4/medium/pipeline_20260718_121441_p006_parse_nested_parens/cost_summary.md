# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1393.13`
- Total tokens: input_tokens=`10796690`, output_tokens=`58878`, total_tokens=`10855568`, cached_input_tokens=`10494848`, reasoning_output_tokens=`21012`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 281.98 | 813208 | 13219 | 826427 | 749312 | 6023 |
| eval | codex | gpt-5.4 | medium | Success | 87.27 | 169257 | 3674 | 172931 | 133248 | 1414 |
| verify | codex | gpt-5.4 | medium | Fail | 1023.88 | 9814225 | 41985 | 9856210 | 9612288 | 13575 |
| **total** |  |  |  |  | **1393.13** | **10796690** | **58878** | **10855568** | **10494848** | **21012** |

