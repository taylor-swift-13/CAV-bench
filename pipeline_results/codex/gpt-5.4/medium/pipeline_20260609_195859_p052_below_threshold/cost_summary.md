# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1309.69`
- Total tokens: input_tokens=`6360005`, output_tokens=`41870`, total_tokens=`6401875`, cached_input_tokens=`6005760`, reasoning_output_tokens=`14647`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 265.58 | 964024 | 7791 | 971815 | 866176 | 1958 |
| eval | codex | gpt-5.4 | medium | Success | 103.96 | 119215 | 3272 | 122487 | 102784 | 583 |
| verify | codex | gpt-5.4 | medium | Fail | 940.15 | 5276766 | 30807 | 5307573 | 5036800 | 12106 |
| **total** |  |  |  |  | **1309.69** | **6360005** | **41870** | **6401875** | **6005760** | **14647** |

