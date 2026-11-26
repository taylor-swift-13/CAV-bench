# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2676.22`
- Total tokens: input_tokens=`12412683`, output_tokens=`115438`, total_tokens=`12528121`, cached_input_tokens=`11875584`, reasoning_output_tokens=`71395`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1257.31 | 3601602 | 54237 | 3655839 | 3306112 | 37269 |
| eval | codex | gpt-5.4 | medium | Success | 196.53 | 184662 | 9988 | 194650 | 136832 | 7255 |
| verify | codex | gpt-5.4 | medium | Fail | 1222.38 | 8626419 | 51213 | 8677632 | 8432640 | 26871 |
| **total** |  |  |  |  | **2676.22** | **12412683** | **115438** | **12528121** | **11875584** | **71395** |

