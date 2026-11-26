# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1704.90`
- Total tokens: input_tokens=`6567712`, output_tokens=`75649`, total_tokens=`6643361`, cached_input_tokens=`6345984`, reasoning_output_tokens=`54126`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1514.73 | 6388082 | 66237 | 6454319 | 6211200 | 47096 |
| eval | codex | gpt-5.4 | medium | Fail | 190.17 | 179630 | 9412 | 189042 | 134784 | 7030 |
| **total** |  |  |  |  | **1704.90** | **6567712** | **75649** | **6643361** | **6345984** | **54126** |

