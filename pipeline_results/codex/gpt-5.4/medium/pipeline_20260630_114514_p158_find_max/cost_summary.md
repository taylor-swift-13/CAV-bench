# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1907.27`
- Total tokens: input_tokens=`11130135`, output_tokens=`83668`, total_tokens=`11213803`, cached_input_tokens=`10698240`, reasoning_output_tokens=`48555`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 793.34 | 4183886 | 35168 | 4219054 | 3986560 | 23391 |
| eval | codex | gpt-5.4 | medium | Success | 190.79 | 207112 | 9341 | 216453 | 160256 | 6716 |
| verify | codex | gpt-5.4 | medium | Fail | 923.14 | 6739137 | 39159 | 6778296 | 6551424 | 18448 |
| **total** |  |  |  |  | **1907.27** | **11130135** | **83668** | **11213803** | **10698240** | **48555** |

