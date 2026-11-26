# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `472.42`
- Total tokens: input_tokens=`1778908`, output_tokens=`19997`, total_tokens=`1798905`, cached_input_tokens=`1623296`, reasoning_output_tokens=`6037`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 196.67 | 594616 | 8416 | 603032 | 550400 | 3502 |
| eval | codex | gpt-5.4 | medium | Success | 81.57 | 110578 | 3369 | 113947 | 78720 | 1433 |
| verify | codex | gpt-5.4 | medium | Fail | 194.18 | 1073714 | 8212 | 1081926 | 994176 | 1102 |
| **total** |  |  |  |  | **472.42** | **1778908** | **19997** | **1798905** | **1623296** | **6037** |

