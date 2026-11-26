# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1245.75`
- Total tokens: input_tokens=`7693138`, output_tokens=`44627`, total_tokens=`7737765`, cached_input_tokens=`7409280`, reasoning_output_tokens=`23042`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 260.92 | 778003 | 10989 | 788992 | 706944 | 4890 |
| eval | codex | gpt-5.4 | medium | Success | 108.91 | 153459 | 3892 | 157351 | 133760 | 1363 |
| verify | codex | gpt-5.4 | medium | Fail | 875.92 | 6761676 | 29746 | 6791422 | 6568576 | 16789 |
| **total** |  |  |  |  | **1245.75** | **7693138** | **44627** | **7737765** | **7409280** | **23042** |

