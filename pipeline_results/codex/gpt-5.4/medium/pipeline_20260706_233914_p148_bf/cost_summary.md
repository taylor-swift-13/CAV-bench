# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1765.65`
- Total tokens: input_tokens=`9922569`, output_tokens=`77166`, total_tokens=`9999735`, reasoning_output_tokens=`46942`, cached_input_tokens=`9636480`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 833.78 | 3263677 | 34067 | 3297744 | 24563 | 3160448 |
| eval | codex | gpt-5.4 | medium | Success | 235.33 | 259430 | 11916 | 271346 | 8172 | 216448 |
| verify | codex | gpt-5.4 | medium | Fail | 696.54 | 6399462 | 31183 | 6430645 | 14207 | 6259584 |
| **total** |  |  |  |  | **1765.65** | **9922569** | **77166** | **9999735** | **46942** | **9636480** |

