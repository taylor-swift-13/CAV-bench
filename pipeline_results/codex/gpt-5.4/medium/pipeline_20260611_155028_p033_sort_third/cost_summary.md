# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `435.45`
- Total tokens: input_tokens=`1414882`, output_tokens=`16872`, total_tokens=`1431754`, cached_input_tokens=`1292160`, reasoning_output_tokens=`8334`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 311.40 | 1226187 | 12356 | 1238543 | 1143680 | 6075 |
| eval | codex | gpt-5.4 | medium | Fail | 124.05 | 188695 | 4516 | 193211 | 148480 | 2259 |
| **total** |  |  |  |  | **435.45** | **1414882** | **16872** | **1431754** | **1292160** | **8334** |

