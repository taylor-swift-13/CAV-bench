# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2153.93`
- Total tokens: input_tokens=`13260202`, output_tokens=`60717`, total_tokens=`13320919`, reasoning_output_tokens=`27257`, cached_input_tokens=`12692352`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 339.88 | 1117328 | 17118 | 1134446 | 11084 | 1048576 |
| eval | codex | gpt-5.4 | medium | Success | 150.40 | 133621 | 6467 | 140088 | 4339 | 120576 |
| verify | codex | gpt-5.4 | medium | Success | 1663.65 | 12009253 | 37132 | 12046385 | 11834 | 11523200 |
| **total** |  |  |  |  | **2153.93** | **13260202** | **60717** | **13320919** | **27257** | **12692352** |

