# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1054.63`
- Total tokens: input_tokens=`3843513`, output_tokens=`43661`, total_tokens=`3887174`, cached_input_tokens=`3529856`, reasoning_output_tokens=`15344`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 925.73 | 3658912 | 39622 | 3698534 | 3363968 | 14166 |
| eval | codex | gpt-5.4 | medium | Fail | 128.90 | 184601 | 4039 | 188640 | 165888 | 1178 |
| **total** |  |  |  |  | **1054.63** | **3843513** | **43661** | **3887174** | **3529856** | **15344** |

