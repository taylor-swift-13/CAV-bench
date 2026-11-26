# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `680.41`
- Total tokens: input_tokens=`1907124`, output_tokens=`24884`, total_tokens=`1932008`, cached_input_tokens=`1748096`, reasoning_output_tokens=`10405`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 266.20 | 719029 | 10069 | 729098 | 666368 | 4097 |
| eval | codex | gpt-5.4 | medium | Success | 121.13 | 136763 | 4571 | 141334 | 116480 | 2044 |
| verify | codex | gpt-5.4 | medium | Fail | 293.08 | 1051332 | 10244 | 1061576 | 965248 | 4264 |
| **total** |  |  |  |  | **680.41** | **1907124** | **24884** | **1932008** | **1748096** | **10405** |

