# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2839.64`
- Total tokens: input_tokens=`22077510`, output_tokens=`58330`, total_tokens=`22135840`, cached_input_tokens=`21687168`, reasoning_output_tokens=`25063`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 191.92 | 369250 | 7236 | 376486 | 302336 | 2730 |
| eval | codex | gpt-5.4 | medium | Success | 78.84 | 122470 | 2722 | 125192 | 105728 | 848 |
| verify | codex | gpt-5.4 | medium | Fail | 2568.88 | 21585790 | 48372 | 21634162 | 21279104 | 21485 |
| **total** |  |  |  |  | **2839.64** | **22077510** | **58330** | **22135840** | **21687168** | **25063** |

