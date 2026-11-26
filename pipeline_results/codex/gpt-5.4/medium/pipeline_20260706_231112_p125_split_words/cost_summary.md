# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2601.39`
- Total tokens: input_tokens=`12961510`, output_tokens=`125936`, total_tokens=`13087446`, reasoning_output_tokens=`78818`, cached_input_tokens=`12440448`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1436.75 | 4463763 | 72469 | 4536232 | 51605 | 4249088 |
| eval | codex | gpt-5.4 | medium | Success | 196.72 | 156157 | 10241 | 166398 | 8263 | 132352 |
| verify | codex | gpt-5.4 | medium | Fail | 967.92 | 8341590 | 43226 | 8384816 | 18950 | 8059008 |
| **total** |  |  |  |  | **2601.39** | **12961510** | **125936** | **13087446** | **78818** | **12440448** |

