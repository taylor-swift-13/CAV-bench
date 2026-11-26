# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1504.87`
- Total tokens: input_tokens=`14510988`, output_tokens=`66606`, total_tokens=`14577594`, reasoning_output_tokens=`24627`, cached_input_tokens=`14196864`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 226.65 | 870664 | 10717 | 881381 | 4696 | 794880 |
| eval | codex | gpt-5.4 | medium | Success | 53.38 | 84562 | 2222 | 86784 | 614 | 65536 |
| verify | codex | gpt-5.4 | medium | Fail | 1224.84 | 13555762 | 53667 | 13609429 | 19317 | 13336448 |
| **total** |  |  |  |  | **1504.87** | **14510988** | **66606** | **14577594** | **24627** | **14196864** |

